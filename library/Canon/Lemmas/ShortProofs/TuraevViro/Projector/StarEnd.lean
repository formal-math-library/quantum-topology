/-
A labelled state of a surface at one of its vertices, read in the manifold.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Transfer
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarFactors
import Canon.Lemmas.StringNet.ExtendedCylinderUnit

/-!
# The labelled states of an end around one vertex

With the part of a labelled state of the manifold off the star of `p` fixed, a labelled state of
an end that agrees with it off the vertex `q` at `p` is given by colours and states at `p`, and
the labelled states of the manifold that restrict to it are those whose colours and states agree
with these along the fan of `q`.  The coordinates of the state sum map are sums over the labelled
states with given restrictions, and such sums split into the classes of agreement off the star.

## Main definitions

* `ShortProofs.TuraevViroExtended.ReadsEnd`: colours and states at `p` read as a state of an end.

## Main results

* `exists_readsEnd`, `readsEnd_iff_agree`: such colours exist and are fixed along the fan.
* `extractAt_map_comp`, `map_comp_insertAt`: the coordinates of the map.
* `sum_eq_sum_of_eqOffStar`: sums split into the classes.
-/

universe w v u uJ uI uT

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open TuraevViro (DiscClosure RelativeComplex discTransport)
open TuraevViro.Excision (insertAt extractAt)
open TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} (p : Fin m)
  {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (f : Fin n → Fin m)

/-- With the part of `x` off the star, the colours and states `g` at `p` read on the end as `y`. -/
def ReadsEnd (x : LabelledState k C L) (y : LabelledState k C K)
    (g : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C)) : Prop :=
  (∀ e : K.OrdEdge, starLabels p (readLabels k x) g.1 (f e.1.1) (f e.1.2) = y.1 e) ∧
    ∀ t : K.OrdTriangle, starStates k p (readStates k x) g.2 (f t.1.1) (f t.1.2.1) (f t.1.2.2) =
      stateIndex k y.1 t (y.2 t)

variable {k p f} (hf : StrictMono f) (hA : ∀ s ∈ K.faces, s.image f ∈ L.faces)
  {x z : LabelledState k C L} {y : LabelledState k C K}
  {g g' : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C)}

include hf hA in
/-- What reads a labelled state reads its restriction to an end. -/
theorem ReadsStar.readsEnd (h : ReadsStar k p x z g) :
    ReadsEnd k p f x (z.restrict f hf hA k) g :=
  ⟨fun e => h.1 (mapEdge f hf hA e), fun t => h.2 (mapTriangle f hf hA t)⟩

/-- A labelled state of an end is determined by what reads it. -/
theorem ReadsEnd.unique {y' : LabelledState k C K} (h : ReadsEnd k p f x y g)
    (h' : ReadsEnd k p f x y' g) : y = y' :=
  TuraevViro.RelativeComplex.LabelledState.ext' k (funext fun e => (h.1 e).symm.trans (h'.1 e))
    fun t => congrArg (fun i : StateIndex k C => i.2.2.2.val) ((h.2 t).symm.trans (h'.2 t))

variable {q : Fin n} (hp : f q = p)

include hf hA hp in
/-- What reads agrees with the fixed part off the vertex. -/
theorem ReadsEnd.eqOffStar (h : ReadsEnd k p f x y g) :
    EqOffStar k q (x.restrict f hf hA k) y := by
  have hne : ∀ {a : Fin n}, q ≠ a → p ≠ f a := fun {a} ha e =>
    ha (hf.injective (hp.trans e))
  refine ⟨fun e h₁ h₂ => ?_, fun t h₁ h₂ h₃ => ?_⟩
  · rw [← h.1 e, starLabels_off p _ (hne h₁) (hne h₂)]
    exact readLabels_edge k x (mapEdge f hf hA e)
  · rw [← h.2 t, starStates_off k p _ (hne h₁) (hne h₂) (hne h₃) rfl]
    exact readStates_triangle k x (mapTriangle f hf hA t)

include hf hA hp in
/-- **A labelled state of an end that agrees with the fixed part off the vertex is read by some
colours and states.** -/
theorem exists_readsEnd (h : EqOffStar k q (x.restrict f hf hA k) y) :
    ∃ g, ReadsEnd k p f x y g := by
  classical
  let Vl : Finset (Fin n) := Finset.univ.filter fun u => q ≠ u ∧ {q, u} ∈ K.faces
  let El : Finset (Sym2 (Fin n)) := Finset.univ.filter fun e =>
    ∃ u v, e = s(u, v) ∧ q ≠ u ∧ q ≠ v ∧ u ≠ v ∧ {q, u, v} ∈ K.faces
  have hV : ∀ u, u ∈ Vl ↔ q ≠ u ∧ {q, u} ∈ K.faces := fun u => by simp [Vl]
  have hE : ∀ u v, s(u, v) ∈ El ↔ q ≠ u ∧ q ≠ v ∧ u ≠ v ∧ {q, u, v} ∈ K.faces := by
    intro u v
    simp only [El, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨a, b, he, ha, hb, hab, hf⟩ => ?_, fun hh => ⟨u, v, rfl, hh⟩⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab, hf⟩
    · exact ⟨hb, ha, hab.symm, by rwa [Finset.pair_comm]⟩
  let g₀ : (Fin n → SimpleClass C) × (Sym2 (Fin n) → StateIndex k C) :=
    (fun _ => SimpleClass.unit k C, fun _ => Classical.arbitrary _)
  have hr := readsStar_starRead (x := x.restrict f hf hA k) (g₀ := g₀) hV hE h
  set gK := starRead k q Vl El g₀ y
  refine ⟨(Function.extend f gK.1 fun _ => SimpleClass.unit k C,
    Function.extend (Sym2.map f) gK.2 fun _ => Classical.arbitrary _), fun e => ?_, fun t => ?_⟩
  · rw [← hr.1 e, starLabels, starLabels, ← hp]
    simp only [hf.injective.eq_iff, hf.injective.extend_apply]
    split_ifs with h₁ h₂
    · rfl
    · rfl
    · exact (readLabels_edge k x (mapEdge f hf hA e)).trans
        (readLabels_edge k (x.restrict f hf hA k) e).symm
  · have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective hf.injective
    have he : ∀ a b : Fin n, Function.extend (Sym2.map f) gK.2
        (fun _ => Classical.arbitrary _) s(f a, f b) = gK.2 s(a, b) := fun a b =>
      hinj.extend_apply gK.2 _ s(a, b)
    rw [← hr.2 t, starStates, starStates, ← hp]
    simp only [hf.injective.eq_iff, he]
    split_ifs with h₁ h₂ h₃
    · rfl
    · rfl
    · rfl
    · exact (readStates_triangle k x (mapTriangle f hf hA t)).trans
        (readStates_triangle k (x.restrict f hf hA k) t).symm

include hf hp in
/-- The state read at a triangle at the vertex fits the colours. -/
theorem ReadsEnd.mem_states [Fintype (SimpleClass C)] (h : ReadsEnd k p f x y g) {u v : Fin n}
    (hu : q ≠ u) (hv : q ≠ v) (huv : u ≠ v) (hK : {q, u, v} ∈ K.faces) :
    g.2 s(f u, f v) ∈
      starStateSet k p (readLabels k x) (f u) (f v) (g.1 (f u)) (g.1 (f v)) := by
  obtain ⟨t, ht⟩ := exists_ordTriangle_at hu hv huv hK
  have hne : ∀ {a : Fin n}, q ≠ a → p ≠ f a := fun {a} ha e =>
    ha (hf.injective (hp.trans e))
  have him : ({f t.1.1, f t.1.2.1, f t.1.2.2} : Set (Fin m)) = {p, f u, f v} := by
    have := congrArg (f '' ·) ht
    simpa [Set.image_insert_eq, hp] using this
  refine (mem_starStateSet k p _ (hne hu) (hne hv) (fun e => huv (hf.injective e)) rfl rfl
    (hf t.2.1) (hf t.2.2.1) him).2 ?_
  rw [← starStates_eq k p (readStates k x) (hne hu) (hne hv) (fun e => huv (hf.injective e))
    (hf t.2.1) (hf t.2.2.1) him g.2, h.2 t]
  exact Prod.ext (h.1 t.edge0).symm (Prod.ext (h.1 t.edge1).symm (h.1 t.edge2).symm)

include hf hp in
/-- Two colourings read as the same state exactly when they agree at the vertex. -/
theorem ReadsEnd.iff_eq_at (h : ReadsEnd k p f x y g) :
    ReadsEnd k p f x y g' ↔ (∀ d : K.Dart, d.1.1 = q → g'.1 (f d.1.2) = g.1 (f d.1.2)) ∧
      ∀ u v, q ≠ u → q ≠ v → u ≠ v → {q, u, v} ∈ K.faces →
        g'.2 s(f u, f v) = g.2 s(f u, f v) := by
  have hne : ∀ {a : Fin n}, q ≠ a → p ≠ f a := fun {a} ha e =>
    ha (hf.injective (hp.trans e))
  constructor
  · intro h'
    refine ⟨fun d hd => ?_, fun u v hu hv huv hK => ?_⟩
    · have he : ∀ e : K.OrdEdge, e.1.1 = q ∨ e.1.2 = q →
          g'.1 (f (if e.1.1 = q then e.1.2 else e.1.1)) =
            g.1 (f (if e.1.1 = q then e.1.2 else e.1.1)) := by
        intro e he
        have hh := (h'.1 e).trans (h.1 e).symm
        rw [starLabels, starLabels] at hh
        rcases eq_or_ne e.1.1 q with h₁ | h₁
        · rw [if_pos h₁]
          rwa [if_pos (by rw [h₁, hp]), if_pos (by rw [h₁, hp])] at hh
        · have h₂ := he.resolve_left h₁
          rw [if_neg h₁]
          rwa [if_neg (fun e' => hne h₁.symm e'.symm), if_pos (by rw [h₂, hp]),
            if_neg (fun e' => hne h₁.symm e'.symm), if_pos (by rw [h₂, hp])] at hh
      by_cases hlt : d.1.1 < d.1.2
      · have := he ⟨d.1, hlt, d.2.2⟩ (Or.inl hd)
        simpa [hd] using this
      · have hlt' : d.1.2 < d.1.1 := (not_lt.1 hlt).lt_of_ne d.2.1.symm
        have := he ⟨(d.1.2, d.1.1), hlt', by rw [Finset.pair_comm]; exact d.2.2⟩ (Or.inr hd)
        simpa [show d.1.2 ≠ q from fun e => d.2.1 (hd.trans e.symm)] using this
    · obtain ⟨t, ht⟩ := exists_ordTriangle_at hu hv huv hK
      have him : ({f t.1.1, f t.1.2.1, f t.1.2.2} : Set (Fin m)) = {p, f u, f v} := by
        have := congrArg (f '' ·) ht
        simpa [Set.image_insert_eq, hp] using this
      have hh := (h'.2 t).trans (h.2 t).symm
      rwa [starStates_eq k p _ (hne hu) (hne hv) (fun e => huv (hf.injective e)) (hf t.2.1)
          (hf t.2.2.1) him, starStates_eq k p _ (hne hu) (hne hv)
          (fun e => huv (hf.injective e)) (hf t.2.1) (hf t.2.2.1) him] at hh
  · rintro ⟨hV, hE⟩
    refine ⟨fun e => ?_, fun t => ?_⟩
    · rw [← h.1 e, starLabels, starLabels]
      split_ifs with h₁ h₂
      · have h₁' : e.1.1 = q := hf.injective (h₁.trans hp.symm)
        exact hV ⟨e.1, e.2.1.ne, e.2.2⟩ h₁'
      · have h₂' : e.1.2 = q := hf.injective (h₂.trans hp.symm)
        exact hV (Dart.swap ⟨e.1, e.2.1.ne, e.2.2⟩) h₂'
      · rfl
    · rw [← h.2 t]
      by_cases hq : q = t.1.1 ∨ q = t.1.2.1 ∨ q = t.1.2.2
      · obtain ⟨u, v, hu, hv, huv, ht, hK⟩ := exists_corners_of_mem t hq
        have him : ({f t.1.1, f t.1.2.1, f t.1.2.2} : Set (Fin m)) = {p, f u, f v} := by
          have := congrArg (f '' ·) ht
          simpa [Set.image_insert_eq, hp] using this
        rw [starStates_eq k p _ (hne hu) (hne hv) (fun e => huv (hf.injective e)) (hf t.2.1)
            (hf t.2.2.1) him, starStates_eq k p _ (hne hu) (hne hv)
            (fun e => huv (hf.injective e)) (hf t.2.1) (hf t.2.2.1) him, hE u v hu hv huv hK]
      · simp only [not_or] at hq
        rw [starStates_off k p _ (hne hq.1) (hne hq.2.1) (hne hq.2.2) rfl,
          starStates_off k p _ (hne hq.1) (hne hq.2.1) (hne hq.2.2) rfl]

section Lab

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {U : Type} [DecidableEq U] {J : Type uJ} [Fintype J] {I : Type uI}
  [Fintype I] [DecidableEq I] {T : Type uT} {D : LinkData k C U J I T}

/-- A colouring with fitting states on a route labels it. -/
theorem exists_lab_agree {g : (U → J) × (Sym2 U → I)} : ∀ {a b : U} (γ : Route U a b),
    (∀ u v, s(u, v) ∈ γ.edges → g.2 s(u, v) ∈ D.states u v (g.1 u) (g.1 v)) →
      ∃ z : D.Lab γ (g.1 a) (g.1 b), D.Agree γ z g
  | _, _, .nil u, _ => ⟨.nil u _, rfl⟩
  | _, _, .cons (u := u) v γ, h => by
    obtain ⟨z, hz⟩ := exists_lab_agree γ fun a b hab => h a b (List.mem_cons_of_mem _ hab)
    exact ⟨.cons _ ⟨_, h u v List.mem_cons_self⟩ z, rfl, rfl, hz⟩

end Lab

section Agree

open scoped Classical

variable [Fintype (SimpleClass C)] {T : Type uT} {ι : Type} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} {S : DiscClosure K P v} {a b : Fin m} {γ : Route (Fin m) a b}
  {corners : T → Fin 3 → Fin m} {R : Finset T}
  {hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2]}
  {c c' : SimpleClass C} {lab : (linkOf k p x hR).Lab γ c c'}

include hf hp in
/-- **The colourings that read as one state of the end are those that agree with its labelling
of the fan.** -/
theorem readsEnd_iff_agree (hfan : IsFanRoute S f q γ) (h : ReadsEnd k p f x y g)
    (hlab : (linkOf k p x hR).Agree γ lab g) :
    ReadsEnd k p f x y g' ↔ (linkOf k p x hR).Agree γ lab g' := by
  rw [h.iff_eq_at hf hp]
  constructor
  · rintro ⟨hV, hE⟩
    refine LinkData.agree_congr _ hlab (fun u hu => ?_) fun e he => ?_
    · obtain ⟨d, hd, rfl⟩ := hfan.mem_verts_iff.1 hu
      exact (hV d hd).symm
    · induction e using Sym2.ind with | _ u v => ?_
      obtain ⟨u', v', hu, hv, huv, hK, rfl, rfl⟩ := hfan.mem_edges_iff.1 he
      exact (hE u' v' hu hv huv hK).symm
  · intro h'
    refine ⟨fun d hd => LinkData.agree_verts _ h' hlab (hfan.mem_verts_iff.2 ⟨d, hd, rfl⟩),
      fun u v hu hv huv hK => LinkData.agree_edges _ h' hlab
        (hfan.mem_edges_iff.2 ⟨u, v, hu, hv, huv, hK, rfl, rfl⟩)⟩

include hf hp in
/-- The colours that read as a state of the end label its fan. -/
theorem ReadsEnd.exists_lab (hfan : IsFanRoute S f q γ) (h : ReadsEnd k p f x y g) :
    ∃ z : (linkOf k p x hR).Lab γ (g.1 a) (g.1 b), (linkOf k p x hR).Agree γ z g := by
  refine exists_lab_agree γ fun u v huv => ?_
  obtain ⟨u', v', hu, hv, huv', hK, rfl, rfl⟩ := hfan.mem_edges_iff.1 huv
  exact h.mem_states hf hp hu hv huv' hK

end Agree

section Classes

/-- Sums over labelled states are equal when they are on every class of agreement off the
star. -/
theorem sum_eq_sum_of_eqOffStar [Fintype (LabelledState k C L)] {M : Type*} [AddCommMonoid M]
    {F G : LabelledState k C L → M} [∀ x : LabelledState k C L, DecidablePred (EqOffStar k p x)]
    (h : ∀ x : LabelledState k C L, ∑ y ∈ Finset.univ.filter (EqOffStar k p x), F y =
      ∑ y ∈ Finset.univ.filter (EqOffStar k p x), G y) : ∑ y, F y = ∑ y, G y := by
  classical
  let s : Setoid (LabelledState k C L) :=
    ⟨EqOffStar k p, fun x => ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
      fun {x y} h => ⟨fun e h₁ h₂ => (h.1 e h₁ h₂).symm, fun t h₁ h₂ h₃ => (h.2 t h₁ h₂ h₃).symm⟩,
      fun {x y z} h h' => ⟨fun e h₁ h₂ => (h'.1 e h₁ h₂).trans (h.1 e h₁ h₂),
        fun t h₁ h₂ h₃ => (h'.2 t h₁ h₂ h₃).trans (h.2 t h₁ h₂ h₃)⟩⟩
  rw [Finset.sum_partition s, Finset.sum_partition s]
  refine Finset.sum_congr rfl fun c _ => ?_
  induction c using Quotient.inductionOn with | _ x => ?_
  have hx : ∀ y : LabelledState k C L, Quotient.mk s y = Quotient.mk s x ↔ EqOffStar k p x y :=
    fun y => Quotient.eq.trans ⟨s.iseqv.symm, s.iseqv.symm⟩
  simp only [hx]
  exact (Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl).trans
    ((h x).trans (Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl))

end Classes

section Coordinates

variable {n' : ℕ} {K' : PreAbstractSimplicialComplex (Fin n')} {ι : Type}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q) [Fintype (LabelledState k C L)] (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) [Fintype ι]

omit [Fintype ι] in
/-- Maps out of a state space that agree on the vectors of all labelled states are equal. -/
theorem ext_insertAt {M : Type*} [AddCommGroup M] [Module k M] {F G : S.space k Y →ₗ[k] M}
    (h : ∀ y : LabelledState k C K, F ∘ₗ insertAt k S Y y = G ∘ₗ insertAt k S Y y) : F = G := by
  classical
  refine StringNet.discLabelIncl_hom_ext k S.toMap S.orientation S.base (S.colours Y) fun l z => ?_
  have : Finite (∀ t : K.OrdTriangle, DiscClosure.State k l t) :=
    have : Finite K.OrdTriangle := Subtype.finite
    inferInstance
  let _ : Fintype (∀ t : K.OrdTriangle, DiscClosure.State k l t) := Fintype.ofFinite _
  have hz : ∑ σ, S.labelledInsert k Y l σ (S.labelledExtract k Y l σ z) = z :=
    (LinearMap.sum_apply Finset.univ
      (fun σ => S.labelledInsert k Y l σ ∘ₗ S.labelledExtract k Y l σ) z).symm.trans
      (LinearMap.congr_fun (TuraevViro.Excision.sum_labelledInsert_labelledExtract k S Y l) z)
  refine ((congrArg (fun v => F (StringNet.discLabelIncl k S.toMap S.orientation S.base
    (S.colours Y) l v)) hz).symm.trans ?_).trans
    (congrArg (fun v => G (StringNet.discLabelIncl k S.toMap S.orientation S.base
      (S.colours Y) l v)) hz)
  let inc := StringNet.discLabelIncl k S.toMap S.orientation S.base (S.colours Y) l
  refine (congrArg F (map_sum inc _ Finset.univ)).trans ((map_sum F _ Finset.univ).trans
    (Eq.trans (Finset.sum_congr rfl fun σ _ => LinearMap.congr_fun (h ⟨l, σ⟩) _)
      ((congrArg G (map_sum inc _ Finset.univ)).trans (map_sum G _ Finset.univ)).symm))

omit [Fintype ι] in
open Classical in
/-- **A coordinate of the map**, after any map. -/
theorem extractAt_map_comp {M : Type*} [AddCommGroup M] [Module k M] (G : M →ₗ[k] S.space k Y)
    (y' : LabelledState k C K') :
    extractAt k S' Y y' ∘ₗ W.map k Y r D ∘ₗ G =
      ∑ z : LabelledState k C L,
        if h : z.restrict W.target W.target_strictMono W.image_target_mem k = y' then
          W.stateWeight k ⟨r.1, r.2.1⟩ D z •
            (discTransport k (fun j => (W.discSides_eq Y z.1 j).trans
              (S'.discSides_congr Y (congrArg Sigma.fst h) j)) ∘ₗ
              extractAt k S Y (z.restrict W.source W.source_strictMono W.image_source_mem k) ∘ₗ G)
        else 0 := by
  refine LinearMap.ext fun a => ?_
  rw [W.map_eq_sum k Y r D]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · rw [LinearMap.smul_apply]
    congr 1
    subst h
    exact (LinearMap.congr_fun (TuraevViro.Excision.extractAt_comp_insertAt k S' Y
      (x := z.restrict W.target W.target_strictMono W.image_target_mem k) rfl) _).trans
        (LinearMap.congr_fun (TuraevViro.discTransport_comp k _ _) _)
  · have h0 := LinearMap.congr_fun (TuraevViro.Excision.extractAt_comp_insertAt_of_ne k S' Y h)
      (discTransport k (W.discSides_eq Y z.1)
        (extractAt k S Y (z.restrict W.source W.source_strictMono W.image_source_mem k) (G a)))
    exact (congrArg (_ • ·) h0).trans (smul_zero _)

omit [Fintype ι] [Fintype (LabelledState k C L)] in
/-- The component of a labelled state on the vector of its restriction to the source. -/
theorem stateTerm_comp_insertAt (z : LabelledState k C L) {y : LabelledState k C K}
    (h : z.restrict W.source W.source_strictMono W.image_source_mem k = y) :
    W.stateTerm k Y z ∘ₗ insertAt k S Y y =
      insertAt k S' Y (z.restrict W.target W.target_strictMono W.image_target_mem k) ∘ₗ
        discTransport k (fun j => (S.discSides_congr Y (congrArg Sigma.fst h.symm) j).trans
          (W.discSides_eq Y z.1 j)) := by
  subst h
  have h1 := TuraevViro.Excision.extractAt_comp_insertAt k S Y
    (x := z.restrict W.source W.source_strictMono W.image_source_mem k) rfl
  refine LinearMap.ext fun a => congrArg (S'.stateInsert k Y _ (W.targetState k z)) ?_
  exact (congrArg (discTransport k (W.discSides_eq Y z.1)) (LinearMap.congr_fun h1 a)).trans
    (LinearMap.congr_fun (TuraevViro.discTransport_comp k _ _) a)

omit [Fintype ι] [Fintype (LabelledState k C L)] in
/-- The component of a labelled state kills the vectors of other states of the source. -/
theorem stateTerm_comp_insertAt_of_ne (z : LabelledState k C L) {y : LabelledState k C K}
    (h : z.restrict W.source W.source_strictMono W.image_source_mem k ≠ y) :
    W.stateTerm k Y z ∘ₗ insertAt k S Y y = 0 := by
  have h1 := TuraevViro.Excision.extractAt_comp_insertAt_of_ne k S Y (Ne.symm h)
  refine LinearMap.ext fun a => ?_
  exact (congrArg (fun v => S'.stateInsert k Y _ (W.targetState k z)
    (discTransport k (W.discSides_eq Y z.1) v)) (LinearMap.congr_fun h1 a)).trans
      ((congrArg (S'.stateInsert k Y _ (W.targetState k z)) (map_zero _)).trans (map_zero _))

omit [Fintype ι] in
open Classical in
/-- **The map on the vector of a labelled state**, before any map. -/
theorem map_comp_insertAt {M : Type*} [AddCommGroup M] [Module k M] (G : S'.space k Y →ₗ[k] M)
    (y : LabelledState k C K) :
    G ∘ₗ W.map k Y r D ∘ₗ insertAt k S Y y =
      ∑ z : LabelledState k C L,
        if h : z.restrict W.source W.source_strictMono W.image_source_mem k = y then
          W.stateWeight k ⟨r.1, r.2.1⟩ D z •
            (G ∘ₗ insertAt k S' Y (z.restrict W.target W.target_strictMono W.image_target_mem k) ∘ₗ
              discTransport k (fun j => (S.discSides_congr Y (congrArg Sigma.fst h.symm) j).trans
                (W.discSides_eq Y z.1 j)))
        else 0 := by
  refine LinearMap.ext fun a => ?_
  rw [W.map_eq_sum k Y r D]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · exact congrArg (fun v => _ • G v)
      (LinearMap.congr_fun (stateTerm_comp_insertAt W Y z h) a)
  · exact (congrArg (fun v => _ • G v)
      (LinearMap.congr_fun (stateTerm_comp_insertAt_of_ne W Y z h) a)).trans
        ((congrArg (_ • ·) (map_zero G)).trans (smul_zero _))

end Coordinates

end ShortProofs.TuraevViroExtended
