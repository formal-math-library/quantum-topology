/-
The coefficients of the map of a relative complex as positional state sums.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.RelativeMoves.UniformModel
import Canon.Lemmas.SimplicialComplex.ConeCompletion
import Canon.Lemmas.StateSum.Graded.GhostCone
import Canon.Lemmas.TuraevViro.Extended.Composition.CommonCells
import Canon.Lemmas.TuraevViro.Extended.Composition.StateMaps

/-!
# The map of a relative complex by the data on its two ends

The summand of a labelled state depends only on the labels and states on the two ends, so the
map is a sum over these data.  The coefficient of given data is, up to a factor of the ends, the
power of the inverse dimension of the category with the number of vertices times a positional
state sum, in which the dimensions weigh the edges and the data freeze the states of the
triangles of the ends.

## Main definitions

* `ShortProofs.TuraevViroRelative.endWeight`: the weights that freeze the states of one end.
* `ShortProofs.TuraevViroRelative.frozenSum`: the normalised positional sum of given data.

## Main results

* `ShortProofs.TuraevViroRelative.map_eq_map_of_frozenSum_eq`: two relative complexes with the
  same common cells and the same frozen sums have the same map.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroRelative

open CategoryTheory MonoidalCategory TensorCat StateSum TuraevViro PreAbstractSimplicialComplex
open scoped TensorProduct

section Cells

variable {k : Type*} [Field k] {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]

omit [Fintype X] in
/-- The number of factors of an injection that land on a point, as a product. -/
theorem prod_ite_eq_of_injective {f : A → X} (hf : Function.Injective f) (F : A → k) (x : X)
    [DecidableEq X] (y : k) (hy : ∀ a, f a = x → F a = y) :
    ∏ a, (if f a = x then F a else 1) = if x ∈ Set.range f then y else 1 := by
  classical
  by_cases h : x ∈ Set.range f
  · obtain ⟨a, rfl⟩ := h
    rw [Fintype.prod_eq_single a fun b hb => if_neg (hf.ne hb), if_pos rfl,
      if_pos (Set.mem_range_self a), hy a rfl]
  · rw [if_neg h]
    exact Finset.prod_eq_one fun a _ => if_neg fun h' => h ⟨a, h'⟩

open Classical in
/-- The factors of the cells are those of inner cells times corrections at the cells of the two
ends. -/
theorem finprod_cellFactor {f : A → X} {g : B → X} (hf : Function.Injective f)
    (hg : Function.Injective g) (inner boundary : X → k) (hi : ∀ x, inner x ≠ 0) :
    ∏ᶠ x, RelativeComplex.cellFactor k (x ∈ Set.range f) (x ∈ Set.range g) (inner x) (boundary x) =
      (∏ x, inner x) *
        (∏ a, (if f a ∈ Set.range g then 1 else boundary (f a)) * (inner (f a))⁻¹) *
        ∏ b, (if g b ∈ Set.range f then 1 else boundary (g b) * (inner (g b))⁻¹) := by
  rw [finprod_eq_prod_of_fintype]
  have key : ∀ x, RelativeComplex.cellFactor k (x ∈ Set.range f) (x ∈ Set.range g) (inner x)
      (boundary x) =
      inner x * (∏ a, if f a = x then
          (if f a ∈ Set.range g then 1 else boundary (f a)) * (inner (f a))⁻¹ else 1) *
        ∏ b, (if g b = x then
          (if g b ∈ Set.range f then 1 else boundary (g b) * (inner (g b))⁻¹) else 1) := by
    intro x
    rw [prod_ite_eq_of_injective hf _ x
        ((if x ∈ Set.range g then 1 else boundary x) * (inner x)⁻¹) fun a ha => by rw [ha],
      prod_ite_eq_of_injective hg _ x
        (if x ∈ Set.range f then 1 else boundary x * (inner x)⁻¹) fun b hb => by rw [hb],
      RelativeComplex.cellFactor]
    by_cases h₁ : x ∈ Set.range f <;> by_cases h₂ : x ∈ Set.range g <;>
      simp [h₁, h₂] <;> field_simp [hi x]
  simp only [key, Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (congrArg _ ?_) ?_ <;>
    rw [Finset.prod_comm] <;>
    simp only [Finset.prod_ite_eq, Finset.mem_univ, if_true, Finset.prod_mul_distrib]

end Cells

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n n' m m' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}

variable (C) in
/-- Labels of the edges and states of the triangles of an end. -/
abbrev EndState (A : PreAbstractSimplicialComplex (Fin n)) : Type u :=
  Σ l : A.OrdEdge → SimpleClass C, ∀ t : A.OrdTriangle, DiscClosure.State k l t

open Classical in
/-- The weights that freeze the states on the image of an end under `f` to those of `β`. -/
def endWeight {A : PreAbstractSimplicialComplex (Fin n)} (f : Fin n → ℕ) (β : EndState k C A)
    (x y z : ℕ) (i : StateIndex k C) : k :=
  ∏ᶠ t : A.OrdTriangle, if (f t.1.1, f t.1.2.1, f t.1.2.2) = (x, y, z) then
    (if i = stateIndex k β.1 t (β.2 t) then 1 else 0) else 1

/-- An edge of a closed surface with discs is a side of a triangle. -/
theorem exists_triangle_of_edge (S : DiscClosure K P v) (e : K.OrdEdge) :
    ∃ t : K.OrdTriangle, e = t.edge0 ∨ e = t.edge1 ∨ e = t.edge2 := by
  classical
  have key : ∀ (d : K.Dart) (t : K.OrdTriangle), S.face d = Sum.inl t →
      d.edge = t.edge0 ∨ d.edge = t.edge1 ∨ d.edge = t.edge2 := by
    intro d t hd
    set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) with hb
    have h0 : S.face (t.side b 0) = Sum.inl t := S.face_side t
    have hfin : Finite K.Dart := Subtype.finite
    obtain ⟨j, hj⟩ := ((S.face_eq_iff _ _).1 (h0.trans hd.symm)).exists_nat_pow_eq
    have hpow : ∀ j : ℕ, ∃ i : Fin 3, ((S.rot⁻¹ * Dart.flip K) ^ j) (t.side b 0) = t.side b i := by
      intro j
      induction j with
      | zero => exact ⟨0, rfl⟩
      | succ j ih =>
        obtain ⟨i, hi⟩ := ih
        exact ⟨i + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hi]; exact S.next_side t i⟩
    obtain ⟨i, hi⟩ := hpow j
    obtain rfl : d = t.side b i := hj.symm.trans hi
    have h01 : t.1.1 < t.1.2.1 := t.2.1
    have h12 : t.1.2.1 < t.1.2.2 := t.2.2.1
    have h02 := h01.trans h12
    rcases Bool.eq_false_or_eq_true b with hb' | hb' <;> rw [hb'] <;> fin_cases i <;>
      simp [Dart.edge, OrdTriangle.side, Dart.swap, h01, h12, h02, not_lt.2 h01.le,
        not_lt.2 h12.le, not_lt.2 h02.le] <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  obtain ⟨d, rfl⟩ := Dart.edge_surjective e
  rcases hd : S.face d with t | j
  · exact ⟨t, key d t hd⟩
  · obtain ⟨t, ht⟩ := S.disc_opposite d j hd
    refine ⟨t, ?_⟩
    rw [(Dart.edge_eq_iff d d.swap).2 (Or.inr rfl)]
    exact key _ t ht

/-- The recorded states on all triangles of a surface determine the labels and the states. -/
theorem endState_eq_of_stateIndex_eq (S : DiscClosure K P v) {x y : EndState k C K}
    (h : ∀ t, stateIndex k x.1 t (x.2 t) = stateIndex k y.1 t (y.2 t)) : x = y := by
  obtain ⟨l, σ⟩ := x
  obtain ⟨l', σ'⟩ := y
  have hl : l = l' := funext fun e => by
    obtain ⟨t, ht⟩ := exists_triangle_of_edge S e
    have := h t
    rcases ht with rfl | rfl | rfl
    · exact congrArg Sigma.fst this
    · exact congrArg (fun i : StateIndex k C => i.2.1) this
    · exact congrArg (fun i : StateIndex k C => i.2.2.1) this
  subst hl
  obtain rfl : σ = σ' := funext fun t => by simpa [stateIndex] using h t
  rfl

variable {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {L' : PreAbstractSimplicialComplex (Fin m')} {Q' : Set (Fin 4 → Fin m')}
  (W : RelativeComplex S S' L Q)

/-- The weights that freeze the states of both ends, read in the natural numbers. -/
def frozenWeight (β : EndState k C K × EndState k C K') (x y z : ℕ) (i : StateIndex k C) : k :=
  endWeight k (fun a => (W.source a : ℕ)) β.1 x y z i *
    endWeight k (fun a => (W.target a : ℕ)) β.2 x y z i

variable [Fintype (SimpleClass C)]

/-- The positional sum with the states of the two ends frozen to `β`, times the factors of inner
vertices at all vertices. -/
def frozenSum (M : LabelModel.{w, u, u, v} k (SimpleClass C) (StateIndex k C))
    (β : EndState k C K × EndState k C K') : k :=
  (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ ^ m *
    positionalSum M.gp M.gn ∅ (fun _ _ => M.d) (frozenWeight k W β) (L.map fun x => (x : ℕ))
      {v | ∃ w, w ∉ Q ∧ (fun i => ((w i : Fin m) : ℕ)) = v}

/-- The data of a labelled state on the two ends. -/
abbrev endsState (x : RelativeComplex.LabelledState k C L) :
    EndState k C K × EndState k C K' :=
  (⟨x.1 ∘ W.sourceEdge, W.sourceState k x⟩, ⟨x.1 ∘ W.targetEdge, W.targetState k x⟩)

omit [Fintype (SimpleClass C)] in
open Classical in
/-- The product over the triangles of the weights that freeze an end says that the states at the
images of its triangles are those recorded by the data. -/
theorem finprod_endWeight_eq_ite {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)}
    (f : Fin p → Fin m) (hf : StrictMono f) (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces)
    (β : EndState k C A) (s : L.OrdTriangle → StateIndex k C) :
    ∏ᶠ t : L.OrdTriangle, endWeight k (fun a => (f a : ℕ)) β (t.1.1 : ℕ) (t.1.2.1 : ℕ)
        (t.1.2.2 : ℕ) (s t) =
      if ∀ a, s (RelativeComplex.mapTriangle f hf hA a) = stateIndex k β.1 a (β.2 a)
      then 1 else 0 := by
  have hfin : Finite L.OrdTriangle := Subtype.finite
  have hfinA : Finite A.OrdTriangle := Subtype.finite
  let _ := Fintype.ofFinite L.OrdTriangle
  let _ := Fintype.ofFinite A.OrdTriangle
  simp only [endWeight, finprod_eq_prod_of_fintype]
  rw [Finset.prod_comm]
  have key : ∀ a : A.OrdTriangle, (∏ t : L.OrdTriangle,
      if ((f a.1.1 : ℕ), (f a.1.2.1 : ℕ), (f a.1.2.2 : ℕ)) =
          ((t.1.1 : ℕ), (t.1.2.1 : ℕ), (t.1.2.2 : ℕ)) then
        (if s t = stateIndex k β.1 a (β.2 a) then (1 : k) else 0) else 1) =
      if s (RelativeComplex.mapTriangle f hf hA a) = stateIndex k β.1 a (β.2 a) then 1 else 0 :=
    fun a => ?_
  · simp only [key]
    split_ifs with h
    · exact Finset.prod_eq_one fun a _ => if_pos (h a)
    · obtain ⟨a, ha⟩ := not_forall.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)
  rw [Fintype.prod_eq_single (RelativeComplex.mapTriangle f hf hA a) fun t ht => if_neg fun h => ht
    (Subtype.ext (by
      simp only [Prod.mk.injEq, Fin.val_inj] at h
      exact Prod.ext h.1.symm (Prod.ext h.2.1.symm h.2.2.symm)))]
  exact if_pos rfl

omit [Fintype (SimpleClass C)] in
open Classical in
/-- The product over the triangles of the weights that freeze an end is the indicator of its
data. -/
theorem finprod_endWeight {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)}
    {R : Set (Fin 3 → Fin p)} {u : ι → Fin p} (T : DiscClosure A R u) (f : Fin p → Fin m)
    (hf : StrictMono f) (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces) (β : EndState k C A)
    (x : RelativeComplex.LabelledState k C L) :
    ∏ᶠ t : L.OrdTriangle, endWeight k (fun a => (f a : ℕ)) β (t.1.1 : ℕ) (t.1.2.1 : ℕ)
        (t.1.2.2 : ℕ) (stateIndex k x.1 t (x.2 t)) =
      if (⟨x.1 ∘ RelativeComplex.mapEdge f hf hA,
        fun t => x.2 (RelativeComplex.mapTriangle f hf hA t)⟩ : EndState k C A) = β
      then 1 else 0 := by
  rw [finprod_endWeight_eq_ite k f hf hA β fun t => stateIndex k x.1 t (x.2 t)]
  refine if_congr ⟨fun h => endState_eq_of_stateIndex_eq k T h, ?_⟩ rfl rfl
  rintro rfl a
  rfl

variable {M : LabelModel.{w, u, u, v} k (SimpleClass C) (StateIndex k C)}
  (hvan : ∀ a b c d e f i₀ i₁ i₂ i₃, (M.gp a b c d e f i₀ i₁ i₂ i₃ ≠ 0 ∨
      M.gn a b c d e f i₀ i₁ i₂ i₃ ≠ 0) →
    i₀.labels = (d, e, c) ∧ i₁.labels = (d, f, b) ∧ i₂.labels = (e, f, a) ∧ i₃.labels = (c, b, a))
  (hweight : ∀ {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} (P : Set (Fin 4 → Fin m))
      (ℓ : L.OrdEdge → SimpleClass C) (s : ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t)
      (σ : L.OrdTetrahedron),
      tetScalar M.gp M.gn P ℓ (fun t => stateIndex k ℓ t (s t)) σ =
        (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) P
          (fun e => label k (ℓ e)) s σ)

include hvan hweight in
open Classical in
/-- The positional sum with frozen ends is the sum over the labelled states with these data. -/
theorem positionalSum_frozenWeight
    (hface : ∀ t : L.OrdTriangle, ∃ σ : L.OrdTetrahedron,
      t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)
    [Fintype (RelativeComplex.LabelledState k C L)] [Fintype L.OrdEdge]
    (β : EndState k C K × EndState k C K') :
    positionalSum M.gp M.gn ∅ (fun _ _ => M.d) (frozenWeight k W β) (L.map fun x => (x : ℕ))
        {v | ∃ w, w ∉ Q ∧ (fun i => ((w i : Fin m) : ℕ)) = v} =
      ∑ x : RelativeComplex.LabelledState k C L, if endsState k W x = β then
        (∏ e, M.d (x.1 e)) * ∏ᶠ σ : L.OrdTetrahedron, (categoryModel k C).tetrahedronWeight
          (fun a b c => modelBasis k a b c) Qᶜ (fun e => label k (x.1 e)) x.2 σ
      else 0 := by
  have hfinT : Finite L.OrdTriangle := Subtype.finite
  have hfinS : Finite L.OrdTetrahedron := Subtype.finite
  let _ := Fintype.ofFinite L.OrdTriangle
  let _ := Fintype.ofFinite L.OrdTetrahedron
  have hf : IsOrdEmbedding (fun x : Fin m => (x : ℕ)) L (L.map fun x => (x : ℕ)) :=
    ⟨Fin.val_injective, fun _ _ h _ => h, fun s hs => mem_faces_map.2 ⟨s, hs, rfl⟩⟩
  have hP : ∀ σ : L.OrdTetrahedron, (fun x : Fin m => (x : ℕ)) ∘ σ.toFun ∈
      {v : Fin 4 → ℕ | ∃ w, w ∉ Q ∧ (fun i => ((w i : Fin m) : ℕ)) = v} ↔ σ.toFun ∈ Qᶜ := by
    refine fun σ => ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨w, hw, hwσ⟩
    obtain rfl : w = σ.toFun := funext fun i => Fin.val_injective (congrFun hwσ i)
    exact hw
  rw [positionalSum_eq_of_forall_exists_image hf (fun t ht => mem_faces_map.1 ht) (P := Qᶜ)
    (de := fun _ _ => M.d) (wt := fun x y z => frozenWeight k W β x y z) hP (fun _ => rfl)
    (fun _ => rfl)]
  unfold positionalSum
  refine Eq.trans ?_ ((Fintype.sum_sigma _).symm.trans
    (Finset.sum_congr (Finset.ext fun x => by simp) fun _ _ => rfl))
  refine (finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
  have hinj : Function.Injective fun (s : ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t) t =>
      stateIndex k ℓ t (s t) := fun s s' h => funext fun t => by
    simpa [stateIndex] using congrFun h t
  rw [finsum_comp_eq_of_support_subset _ hinj fun s hs => ?_, finsum_eq_sum_of_fintype,
    Finset.sum_mul]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [frozenWeight, Set.mem_empty_iff_false, exists_false, if_false,
      finprod_eq_prod_of_fintype, Finset.prod_mul_distrib, hweight]
    rw [← finprod_eq_prod_of_fintype (M := k), ← finprod_eq_prod_of_fintype (M := k),
      ← finprod_eq_prod_of_fintype (M := k),
      finprod_endWeight k S W.source W.source_strictMono W.image_source_mem β.1 ⟨ℓ, s⟩,
      finprod_endWeight k S' W.target W.target_strictMono W.image_target_mem β.2 ⟨ℓ, s⟩]
    by_cases h : endsState k W ⟨ℓ, s⟩ = β
    · rw [if_pos h, if_pos (congrArg Prod.fst h), if_pos (congrArg Prod.snd h)]
      ring
    · rw [if_neg h]
      by_cases h₁ : (endsState k W ⟨ℓ, s⟩).1 = β.1
      · rw [if_pos h₁, if_neg fun h₂ => h (Prod.ext h₁ h₂)]
        ring
      · rw [if_neg h₁]
        ring
  · have hlab : ∀ t, (s t).labels = (ℓ t.edge0, ℓ t.edge1, ℓ t.edge2) := by
      intro t
      obtain ⟨σ, hσ⟩ := hface t
      have hne := left_ne_zero_of_mul hs
      rw [finprod_eq_prod_of_fintype, Finset.prod_ne_zero_iff] at hne
      have h := hne σ (Finset.mem_univ σ)
      rw [if_neg (by simp)] at h
      have hv := hvan (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0) (ℓ σ.face0.edge0)
        (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (s σ.face0) (s σ.face1) (s σ.face2) (s σ.face3) (by
          unfold tetScalar at h
          split_ifs at h
          · exact Or.inl h
          · exact Or.inr h)
      rcases hσ with rfl | rfl | rfl | rfl
      exacts [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
    have hex : ∀ t, ∃ i : DiscClosure.State k ℓ t, stateIndex k ℓ t i = s t := by
      intro t
      have h := hlab t
      rcases hst : s t with ⟨a, b, c, i⟩
      rw [hst] at h
      simp only [StateIndex.labels, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨i, rfl⟩
    choose s' hs' using hex
    exact ⟨s', funext hs'⟩

omit hvan hweight in
open Classical in
/-- The factors of the cells, with those of inner cells taken out. -/
theorem cellWeight_eq [Fintype L.OrdEdge] [Fintype K.OrdEdge] [Fintype K'.OrdEdge]
    [Fintype ι] (hd : ∀ j, M.d j = PivotalCategoryB.scalarDim k j.out) (hd0 : ∀ j, M.d j ≠ 0)
    (hdim : (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (ℓ : L.OrdEdge → SimpleClass C) :
    W.cellWeight k r D ℓ =
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ ^ m *
      ((∏ a : Fin n, (if W.source a ∈ Set.range W.target then 1 else D.1⁻¹) *
          (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹⁻¹) *
        (∏ b : Fin n', if W.target b ∈ Set.range W.source then 1 else
          D.1⁻¹ * (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹⁻¹) *
        (∏ a : K.OrdEdge, (if W.sourceEdge a ∈ Set.range W.targetEdge then 1 else
          r.1 ((ℓ ∘ W.sourceEdge) a)) * (M.d ((ℓ ∘ W.sourceEdge) a))⁻¹) *
        ∏ b : K'.OrdEdge, if W.targetEdge b ∈ Set.range W.sourceEdge then 1 else
          r.1 ((ℓ ∘ W.targetEdge) b) * (M.d ((ℓ ∘ W.targetEdge) b))⁻¹) *
      ∏ e, M.d (ℓ e) := by
  classical
  have hinjE : ∀ {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {f : Fin p → Fin m}
      (hf : StrictMono f) (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces),
      Function.Injective (RelativeComplex.mapEdge f hf hA) := fun hf hA e e' h =>
    Subtype.ext (Prod.ext (hf.injective (congrArg (fun x => x.1.1) h))
      (hf.injective (congrArg (fun x => x.1.2) h)))
  unfold RelativeComplex.cellWeight
  rw [finprod_cellFactor W.source_strictMono.injective W.target_strictMono.injective (fun _ => _)
      (fun _ => _) fun _ => inv_ne_zero hdim,
    finprod_cellFactor (hinjE W.source_strictMono W.image_source_mem)
      (hinjE W.target_strictMono W.image_target_mem) _ _ fun e => hd (ℓ e) ▸ hd0 _,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [← hd, Function.comp_apply, Finset.prod_mul_distrib]
  ring_nf

variable (W' : RelativeComplex S S' L' Q') [Fintype ι] (Y : ι → Center C)

include hvan hweight in
omit W' in
open Classical in
/-- The coefficient of the data `β` in the map. -/
theorem sum_stateWeight_eq [Fintype L.OrdEdge] [Fintype K.OrdEdge] [Fintype K'.OrdEdge]
    [Fintype (RelativeComplex.LabelledState k C L)]
    (hd : ∀ j, M.d j = PivotalCategoryB.scalarDim k j.out) (hd0 : ∀ j, M.d j ≠ 0)
    (hdim : (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out) ≠ 0)
    (hface : ∀ t : L.OrdTriangle, ∃ σ : L.OrdTetrahedron,
      t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (β : EndState k C K × EndState k C K') :
    ∑ x : RelativeComplex.LabelledState k C L,
        (if endsState k W x = β then W.stateWeight k r D x else 0) =
      ((∏ a : Fin n, (if W.source a ∈ Set.range W.target then 1 else D.1⁻¹) *
          (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹⁻¹) *
        (∏ b : Fin n', if W.target b ∈ Set.range W.source then 1 else
          D.1⁻¹ * (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹⁻¹) *
        (∏ a : K.OrdEdge, (if W.sourceEdge a ∈ Set.range W.targetEdge then 1 else
          r.1 (β.1.1 a)) * (M.d (β.1.1 a))⁻¹) *
        ∏ b : K'.OrdEdge, if W.targetEdge b ∈ Set.range W.sourceEdge then 1 else
          r.1 (β.2.1 b) * (M.d (β.2.1 b))⁻¹) * frozenSum k W M β := by
  classical
  rw [frozenSum, positionalSum_frozenWeight k W hvan hweight hface β, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · subst h
    rw [RelativeComplex.stateWeight, cellWeight_eq k W hd hd0 hdim r D]
    ring
  · simp

include hvan hweight in
/-- **Equal frozen sums give equal maps.**  Two relative complexes between the same surfaces,
with the same common vertices and with every triangle in a tetrahedron, have the same map when
their frozen sums agree for all data on the ends. -/
theorem map_eq_map_of_frozenSum_eq
    (hd : ∀ j, M.d j = PivotalCategoryB.scalarDim k j.out) (hd0 : ∀ j, M.d j ≠ 0)
    (hdim : (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out) ≠ 0)
    (hends : ∀ a b, W.source a = W.target b ↔ W'.source a = W'.target b)
    (hface : ∀ t : L.OrdTriangle, ∃ σ : L.OrdTetrahedron,
      t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)
    (hface' : ∀ t : L'.OrdTriangle, ∃ σ : L'.OrdTetrahedron,
      t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)
    (hsum : ∀ β, frozenSum k W M β = frozenSum k W' M β)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    W.map k Y r D = W'.map k Y r D := by
  classical
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite K'.OrdEdge := Subtype.finite
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L'.OrdEdge := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  have : Finite K'.OrdTriangle := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  have : Finite L'.OrdTriangle := Subtype.finite
  let _ := Fintype.ofFinite K.OrdEdge
  let _ := Fintype.ofFinite K'.OrdEdge
  let _ := Fintype.ofFinite L.OrdEdge
  let _ := Fintype.ofFinite L'.OrdEdge
  let _ := Fintype.ofFinite (RelativeComplex.LabelledState k C L)
  let _ := Fintype.ofFinite (RelativeComplex.LabelledState k C L')
  let _ := Fintype.ofFinite (EndState k C K × EndState k C K')
  have hrange : ∀ {A B X X' : Type} {f : A → X} {g : B → X} {f' : A → X'} {g' : B → X'},
      (∀ a b, f a = g b ↔ f' a = g' b) →
        (∀ a, f a ∈ Set.range g ↔ f' a ∈ Set.range g') ∧
          ∀ b, g b ∈ Set.range f ↔ g' b ∈ Set.range f' := fun h =>
    ⟨fun a => ⟨fun ⟨b, hb⟩ => ⟨b, ((h a b).1 hb.symm).symm⟩,
        fun ⟨b, hb⟩ => ⟨b, ((h a b).2 hb.symm).symm⟩⟩,
      fun b => ⟨fun ⟨a, ha⟩ => ⟨a, (h a b).1 ha⟩, fun ⟨a, ha⟩ => ⟨a, (h a b).2 ha⟩⟩⟩
  obtain ⟨hV, hV'⟩ := hrange hends
  obtain ⟨hE, hE'⟩ := hrange (f := W.sourceEdge) (g := W.targetEdge) (f' := W'.sourceEdge)
    (g' := W'.targetEdge) fun a b => by
      refine ⟨fun h => Subtype.ext (Prod.ext ?_ ?_), fun h => Subtype.ext (Prod.ext ?_ ?_)⟩
      exacts [(hends _ _).1 (congrArg (fun e => e.1.1) h),
        (hends _ _).1 (congrArg (fun e => e.1.2) h),
        (hends _ _).2 (congrArg (fun e => e.1.1) h), (hends _ _).2 (congrArg (fun e => e.1.2) h)]
  -- the summand of data that fit together
  let T : EndState k C K × EndState k C K' → (S.space k Y →ₗ[k] S'.space k Y) := fun β =>
    if h : ∀ j, S.discSides Y β.1.1 j = S'.discSides Y β.2.1 j then
      S'.stateInsert k Y β.2.1 β.2.2 ∘ₗ
        discTransport k (a := S.discSides Y β.1.1) (b := S'.discSides Y β.2.1) h ∘ₗ
        S.stateExtract k Y β.1.1 β.1.2
    else 0
  have key : ∀ {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
      (W : RelativeComplex S S' L Q) [Fintype (RelativeComplex.LabelledState k C L)],
      W.map k Y r D = ∑ β, (∑ x : RelativeComplex.LabelledState k C L,
        (if endsState k W x = β then W.stateWeight k ⟨r.1, r.2.1⟩ D x else 0)) • T β := by
    intro m L Q W _
    rw [W.map_eq_sum k Y r D]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (endsState k W x) (fun β _ h => by rw [if_neg (Ne.symm h), zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    refine congrArg _ ?_
    simp only [T]
    rw [dif_pos (W.discSides_eq Y x.1)]
    rfl
  rw [key W, key W']
  refine Finset.sum_congr rfl fun β _ => congrArg (· • T β) ?_
  rw [sum_stateWeight_eq k W hvan hweight hd hd0 hdim hface ⟨r.1, r.2.1⟩ D β,
    sum_stateWeight_eq k W' hvan hweight hd hd0 hdim hface' ⟨r.1, r.2.1⟩ D β, hsum β]
  simp only [hV, hV', hE, hE']

end ShortProofs.TuraevViroRelative
