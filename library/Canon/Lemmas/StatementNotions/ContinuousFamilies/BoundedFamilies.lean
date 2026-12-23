/-
One family of homeomorphisms that contains all those with given linear parts.
-/
import Canon.Lemmas.PiecewiseLinear.LatticeRepresentation
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Pieces
import Canon.Lemmas.StatementNotions.PLPolytope.Semilinear

/-!
# Homeomorphisms with given linear parts lie in one family

In the coordinates of finitely many cubes the coordinates of a piecewise-linear homeomorphism are
maxima of minima of affine functions.  If the linear parts of these are given and their number is
bounded, then finitely many real parameters describe the homeomorphism and its inverse.  The
parameters that describe a homeomorphism form a compact semilinear set.

## Main definitions

* `PLBlob.homeoParameters q K T`: the parameters in `K` that describe a homeomorphism.
* `PLBlob.selection v`: the map with the parameters `v`, whose coordinates are maxima of minima.

## Main results

* `PLBlob.exists_isPLFamily_homeoParameters`: the homeomorphisms that are so described form a
  piecewise-linear family.
* `PLBlob.exists_family_of_bounded`: one family contains all homeomorphisms with given linear parts.
-/

open Function PiecewiseLinear Set Topology

noncomputable section

namespace PiecewiseLinear

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The preimage of a semilinear set under a linear map. -/
theorem IsSemilinear.comp {S : Set F} (hS : IsSemilinear S) (f : E → F)
    (hf : IsLinearMap ℝ f := by exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩) :
    IsSemilinear {x | f x ∈ S} :=
  hS.preimage (hf.mk' f).toAffineMap

theorem isSemilinear_eq_of_isLinearMap [FiniteDimensional ℝ F] (f g : E → F)
    (hf : IsLinearMap ℝ f := by exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (hg : IsLinearMap ℝ g := by exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩) :
    IsSemilinear {x | f x = g x} :=
  isSemilinear_eq (hf.mk' f).toAffineMap (hg.mk' g).toAffineMap

theorem isSemilinear_maxMin_eq {J : Type*} [Fintype J] (c : Finset J → E → ℝ) (v : J → E → ℝ)
    (t : E → ℝ) (hc : ∀ s, IsLinearMap ℝ (c s)) (hv : ∀ j, IsLinearMap ℝ (v j))
    (ht : IsLinearMap ℝ t) :
    IsSemilinear {x | maxMin (fun s => c s x) (fun j => v j x) = t x} := by
  have hle {f g : E → ℝ} (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g) :
      IsSemilinear {x | f x ≤ g x} := by
    simpa using (isSemilinear_pos (hf.mk' f - hg.mk' g).toAffineMap).not
  simp only [le_antisymm_iff, maxMin_le_iff, le_maxMin_iff]
  exact (IsSemilinear.forall_finite fun s => (hle (hc s) ht).or
    (IsSemilinear.exists_mem s.finite_toSet fun j _ => hle (hv j) ht)).and
      (IsSemilinear.exists_finite fun s => (hle ht (hc s)).and
        (IsSemilinear.forall_finset s fun j _ => hle ht (hv j)))

end PiecewiseLinear

namespace PLBlob

variable {k : ℕ} {X : Manifold (k + 1)} {E Y : Type*} {q : Y → X} {K : Set E}
  {T : Bool → E → Y → (Fin X.ambientDim → ℝ)}

variable (q K T) in
/-- The parameters in `K` for which `T true` describes a homeomorphism that fixes the boundary and
`T false` its inverse, both after the map `q`. -/
def homeoParameters : Set E :=
  {w ∈ K | (∀ β y y', q y = q y' → T β w y = T β w y') ∧
    (∀ β y, ∃ y', (q y' : Fin X.ambientDim → ℝ) = T β w y ∧ T (!β) w y' = q y) ∧
    ∀ y, (q y : Fin X.ambientDim → ℝ) ∈ X.boundary.carrier → T true w y = q y}

/-- The parameters of a homeomorphism belong to this set. -/
theorem mem_homeoParameters (hs : Surjective q) {w : E} (hw : w ∈ K) {h : HomeoSpace X}
    (h₁ : ∀ y, T true w y = h (q y)) (h₂ : ∀ y, T false w y = h.toHomeomorph.symm (q y)) :
    w ∈ homeoParameters q K T := by
  refine ⟨hw, fun β y y' hy => ?_, fun β y => ?_, fun y hy => ?_⟩
  · cases β
    · rw [h₂, h₂, hy]
    · rw [h₁, h₁, hy]
  · cases β
    · obtain ⟨y', hy'⟩ := hs (h.toHomeomorph.symm (q y))
      exact ⟨y', by rw [h₂, hy'], by rw [Bool.not_false, h₁, hy', h.apply_symm]⟩
    · obtain ⟨y', hy'⟩ := hs (h (q y))
      exact ⟨y', by rw [h₁, hy'], by rw [Bool.not_true, h₂, hy', h.symm_apply]⟩
  · exact (h₁ y).trans (congrArg Subtype.val (h.apply_incl ⟨_, hy⟩))

variable [NormedAddCommGroup E]

theorem isCompact_homeoParameters [TopologicalSpace Y] [CompactSpace Y] (hq : Continuous q)
    (hK : IsCompact K) (hT : ∀ β, Continuous fun z : E × Y => T β z.1 z.2) :
    IsCompact (homeoParameters q K T) := by
  have hT' (β y) : Continuous fun w => T β w y := (hT β).comp (.prodMk_left y)
  refine hK.inter_right (.and ?_ (.and ?_ ?_)) <;> simp only [ofPred_forall]
  · exact isClosed_iInter fun β => isClosed_iInter fun y => isClosed_iInter fun y' =>
      isClosed_iInter fun _ => isClosed_eq (hT' β y) (hT' β y')
  · refine isClosed_iInter fun β => isClosed_iInter fun y => ?_
    have h : IsClosed {z : E × Y | (q z.2 : Fin X.ambientDim → ℝ) = T β z.1 y ∧
        T (!β) z.1 z.2 = q y} :=
      (isClosed_eq (by fun_prop) ((hT' β y).comp continuous_fst)).and
        (isClosed_eq (hT _) continuous_const)
    refine Eq.subst (Set.ext fun w => ?_) (isClosedMap_fst_of_compactSpace _ h)
    exact ⟨by rintro ⟨⟨_, y'⟩, h, rfl⟩; exact ⟨y', h⟩, fun ⟨y', h⟩ => ⟨(w, y'), h, rfl⟩⟩
  · exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_eq (hT' _ y) continuous_const

variable [NormedSpace ℝ E]

theorem isSemilinear_homeoParameters (hK : IsSemilinear K)
    (hT : ∀ β, IsSemilinear {z : (E × (Fin X.ambientDim → ℝ)) × (Fin X.ambientDim → ℝ) |
      ∃ y, (q y : Fin X.ambientDim → ℝ) = z.1.2 ∧ T β z.1.1 y = z.2}) :
    IsSemilinear (homeoParameters q K T) := by
  have hX := isSemilinear_of_isLocallyCube X.boundary.isCompact X.boundary.isLocallyCube
  refine hK.and (.and ?_ (.and ?_ ?_))
  · refine Eq.subst (Set.ext fun w => forall_congr' fun β => ?_) (IsSemilinear.forall_finite
      fun β => (((hT β).comp fun z => z.1).imp (((hT β).comp fun z => (z.1.1, z.2)).imp
        (isSemilinear_eq_of_isLinearMap (fun z => z.1.2)
          fun z => z.2))).forall_snd.forall_snd.forall_snd)
    exact ⟨fun h y y' hy => h (q y) _ _ ⟨y, rfl, rfl⟩ ⟨y', congrArg _ hy.symm, rfl⟩,
      fun h x a b ⟨y, hy, ha⟩ ⟨y', hy', hb⟩ =>
        ha.symm.trans ((h y y' (Subtype.ext (hy.trans hy'.symm))).trans hb)⟩
  · refine Eq.subst (Set.ext fun w => forall_congr' fun β => ?_) (IsSemilinear.forall_finite
      fun β => ((hT β).imp ((hT !β).comp fun z => ((z.1.1, z.2), z.1.2))).forall_snd.forall_snd)
    exact ⟨fun h y => h (q y) _ ⟨y, rfl, rfl⟩,
      fun h x a ⟨y, (hy : _ = x), (ha : _ = a)⟩ => ha ▸ hy ▸ h y⟩
  · refine Eq.subst (Set.ext fun w => ?_) ((hT true).imp ((hX.comp fun z => z.1.2).imp
      (isSemilinear_eq_of_isLinearMap (fun z => z.2) fun z => z.1.2))).forall_snd.forall_snd
    exact ⟨fun h y => h (q y) _ ⟨y, rfl, rfl⟩,
      fun h x a ⟨y, (hy : _ = x), (ha : _ = a)⟩ => ha ▸ hy ▸ h y⟩

/-- The homeomorphisms with these parameters form a piecewise-linear family. -/
theorem exists_isPLFamily_homeoParameters [TopologicalSpace Y] [CompactSpace Y] (hq : Continuous q)
    (hs : Surjective q) (hK : IsCompact K) (hK' : IsSemilinear K)
    (hT : ∀ β, Continuous fun z : E × Y => T β z.1 z.2)
    (hT' : ∀ β, IsSemilinear {z : (E × (Fin X.ambientDim → ℝ)) × (Fin X.ambientDim → ℝ) |
      ∃ y, (q y : Fin X.ambientDim → ℝ) = z.1.2 ∧ T β z.1.1 y = z.2}) :
    ∃ f : homeoParameters q K T → HomeoSpace X, IsPLFamily (fun w => ⇑(f w)) ∧
      ∀ w y, (f w (q y) : Fin X.ambientDim → ℝ) = T true w y := by
  have hc := isCompact_iff_compactSpace.1 (isCompact_homeoParameters hq hK hT)
  let F (β : Bool) (w : homeoParameters q K T) (x : X) : X := ⟨T β w (surjInv hs x), by
    obtain ⟨y', h, -⟩ := w.2.2.2.1 β (surjInv hs x)
    exact h ▸ (q y').2⟩
  have hF (β w y) : (F β w (q y) : Fin X.ambientDim → ℝ) = T β w y :=
    w.2.2.1 β _ _ (surjInv_eq hs _)
  have hFF (β w) : LeftInverse (F (!β) w) (F β w) := fun x => by
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨y', h, h'⟩ := w.2.2.2.1 β y
    rw [show F β w (q y) = q y' from Subtype.ext ((hF β w y).trans h.symm)]
    exact Subtype.ext ((hF _ w y').trans h')
  have hq' := continuous_id (X := homeoParameters q K T).prodMap hq
  have hFc : Continuous fun z : homeoParameters q K T × X => F true z.1 z.2 := by
    refine (hq'.isClosedMap.isQuotientMap hq' (surjective_id.prodMap hs)).continuous_iff.2
      (continuous_induced_rng.2 ?_)
    refine ((hT true).comp (continuous_subtype_val.prodMap continuous_id)).congr fun z => ?_
    exact (hF true z.1 z.2).symm
  have hp : IsPLFamily (F true) := by
    have hz : Continuous fun z : (homeoParameters q K T ×ˢ X.carrier : Set _) =>
      ((⟨z.1.1, z.2.1⟩ : homeoParameters q K T), (⟨z.1.2, z.2.2⟩ : X)) := by fun_prop
    refine isPL_of_isSemilinear_graph (hFc.comp hz) ?_
    refine Eq.subst (Set.ext fun z => ?_)
      (((isSemilinear_homeoParameters hK' hT').comp fun z => z.1.1).and (hT' true))
    constructor
    · rintro ⟨hw, y, hy, h⟩
      exact ⟨⟨hw, hy ▸ (q y).2⟩, .trans (congrArg (fun x => (F true ⟨_, hw⟩ x).1)
        (Subtype.ext hy.symm)) ((hF true ⟨_, hw⟩ y).trans h)⟩
    · rintro ⟨⟨hw, hx⟩, h⟩
      obtain ⟨y, hy⟩ := hs ⟨_, hx⟩
      exact ⟨hw, y, congrArg Subtype.val hy, .trans (hF true ⟨_, hw⟩ y).symm
        ((congrArg (fun x => (F true ⟨_, hw⟩ x).1) hy).trans h)⟩
  refine ⟨fun w => .mk (F true w) (hp.isPL w) ⟨(hFF true w).injective, (hFF false w).surjective⟩
    fun x => ?_, hp, hF true⟩
  obtain ⟨y, hy⟩ := hs (X.incl x)
  refine Subtype.ext (hy ▸ (hF true w y).trans (w.2.2.2.2 y ?_))
  exact hy ▸ x.2

section Selection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N n : ℕ}
  {Λ : Finset (V →ₗ[ℝ] (Fin N → ℝ))}

variable (n Λ) in
/-- The parameters of the maps with `n` affine pieces for each of the linear parts `Λ`. -/
abbrev PieceParameters : Type _ := Fin N → (Λ × Fin n) ⊕ Finset (Λ × Fin n) → ℝ

/-- The map that is given by the parameters `v`: its coordinates are maxima of minima. -/
def selection (v : PieceParameters n Λ) (u : V) (l : Fin N) : ℝ :=
  maxMin (fun s => v l (.inr s)) fun j => j.1.1 u l + v l (.inl j)

theorem continuous_selection [FiniteDimensional ℝ V] :
    Continuous fun z : PieceParameters n Λ × V => selection z.1 z.2 := by
  have h (j : Λ × Fin n) : Continuous j.1.1 := j.1.1.continuous_of_finiteDimensional
  refine continuous_pi fun l => continuous_maxMin.comp (f := fun z : PieceParameters n Λ × V =>
    (fun s => z.1 l (.inr s), fun j => j.1.1 z.2 l + z.1 l (.inl j))) ?_
  exact .prodMk (by fun_prop) (continuous_pi fun j => .add ((continuous_apply l).comp
    ((h j).comp continuous_snd)) (by fun_prop))

theorem isSemilinear_selection : IsSemilinear {z : (PieceParameters n Λ × V) × (Fin N → ℝ) |
    selection z.1.1 z.1.2 = z.2} := by
  have h₁ (l s) : IsLinearMap ℝ fun z : (PieceParameters n Λ × V) × (Fin N → ℝ) =>
    z.1.1 l (.inr s) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ (l) (j : Λ × Fin n) : IsLinearMap ℝ fun z : (PieceParameters n Λ × V) × (Fin N → ℝ) =>
    j.1.1 z.1.2 l + z.1.1 l (.inl j) :=
      ⟨fun x y => by simp [add_add_add_comm], fun c x => by simp [mul_add]⟩
  have h₃ (l) : IsLinearMap ℝ fun z : (PieceParameters n Λ × V) × (Fin N → ℝ) => z.2 l :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  simp only [funext_iff]
  exact .forall_finite fun l => isSemilinear_maxMin_eq _ _ _ (h₁ l) (h₂ l) (h₃ l)

/-- A map with given linear parts has such parameters, with a common bound. -/
theorem HasPieces.exists_selection_eq {Q : Set V} (hQ : Convex ℝ Q) {φ : Q → Fin N → ℝ}
    (hφ : HasPieces Λ n φ) (hc : Continuous φ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hφB : ∀ u, ‖φ u‖ ≤ B) (hΛ : ∀ j : Λ, ∀ u : Q, ‖j.1 u‖ ≤ C) :
    ∃ v : PieceParameters n Λ, (∀ l j, |v l j| ≤ B + C + C) ∧ ∀ u : Q, φ u = selection v u := by
  classical
  obtain ⟨c, hφ⟩ := hφ
  let a (j : Λ × Fin n) : Fin N → ℝ := if ∃ u, φ u = j.1.1 u + c j then c j else 0
  have ha (j) : ‖a j‖ ≤ B + C := by
    simp only [a]
    split_ifs with h
    · obtain ⟨u, hu⟩ := h
      rw [← sub_eq_iff_eq_add'.2 hu]
      exact (norm_sub_le _ _).trans (add_le_add (hφB u) (hΛ j.1 u))
    · simpa using add_nonneg hB hC
  have hv (l : Fin N) : ∃ v : (Λ × Fin n) ⊕ Finset (Λ × Fin n) → ℝ, (∀ j, |v j| ≤ B + C + C) ∧
      ∀ u : Q, φ u l = maxMin (fun s => v (.inr s)) fun j => j.1.1 u l + v (.inl j) := by
    obtain ⟨F, hF⟩ : ∃ F : V → ℝ, ∀ u : Q, F u = φ u l :=
      ⟨extend Subtype.val (fun u => φ u l) 0, fun u => Subtype.val_injective.extend_apply _ _ u⟩
    have hs (u) (hu : u ∈ Q) : ∃ j : Λ × Fin n, F u =
        ((LinearMap.proj l ∘ₗ j.1.1).toAffineMap + .const ℝ _ (a j l)) u := by
      obtain ⟨j, hj⟩ := hφ ⟨u, hu⟩
      have : a j = c j := if_pos ⟨_, hj⟩
      exact ⟨j, (hF ⟨u, hu⟩).trans ((congrFun hj l).trans (this ▸ rfl))⟩
    obtain ⟨c', hc', h⟩ := exists_maxMin_eq hQ
      (continuousOn_iff_continuous_domRestrict.2 (((continuous_apply l).comp hc).congr
        fun u => (hF u).symm)) _ hs (M := B + C + C) (by positivity) fun u hu j =>
      (abs_add_le _ _).trans ((add_le_add ((norm_le_pi_norm (j.1.1 u) l).trans (hΛ j.1 ⟨u, hu⟩))
        ((norm_le_pi_norm (a j) l).trans (ha j))).trans_eq (add_comm _ _))
    refine ⟨Sum.elim (fun j => a j l) c', ?_, fun u => (hF u).symm.trans (h u u.2)⟩
    rintro (j | s)
    · exact (norm_le_pi_norm (a j) l).trans ((ha j).trans (le_add_of_nonneg_right hC))
    · exact hc' s
  choose v hv h using hv
  exact ⟨v, hv, fun u => funext fun l => h l u⟩

end Selection

/-- **Homeomorphisms with given linear parts lie in one family.**  The piecewise-linear
homeomorphisms of `X` that fix the boundary and, like their inverses, are made of affine maps with
the linear parts `Λ`, at most `n` with each of them, belong to one piecewise-linear family with a
compact parameter space. -/
theorem exists_family_of_bounded {r : ℕ} (A : CubeAtlas X (Fin r))
    (Λ : Finset ((Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin X.ambientDim → ℝ))) (n : ℕ) :
    ∃ (m : ℕ) (P : Set (Fin m → ℝ)) (f : P → HomeoSpace X), IsCompact P ∧ IsSemilinear P ∧
      IsPLFamily (fun w => ⇑(f w)) ∧ HomeoSpace.withPieces A Λ n ⊆ range f := by
  obtain ⟨B, hB, hXB⟩ := X.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨C, hC, hΛC⟩ := (isCompact_iUnion fun j : Λ => (isCompact_Icc (a := (0 : Fin (k + 1) → ℝ))
    (b := 1)).image j.1.continuous_of_finiteDimensional).isBounded.exists_pos_norm_le
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin
    (Bool × Fin r × Fin X.ambientDim × ((Λ × Fin n) ⊕ Finset (Λ × Fin n)))
  let q (y : Fin r × cube (k + 1)) : X := A.point y.1 y.2
  let T (β : Bool) (w : Fin m → ℝ) (y : Fin r × cube (k + 1)) : Fin X.ambientDim → ℝ :=
    selection (fun l j => w (e (β, y.1, l, j))) y.2.1
  let M := B + C + C
  have hq : Continuous q := continuous_prod_of_discrete_left.2 fun i => (A.isPL_point i).continuous
  have hs : Surjective q := fun x => by
    obtain ⟨i, u, h⟩ := A.exists_point_eq x
    exact ⟨(i, u), h⟩
  have he (β l j) : Continuous fun z : Fin r × (Fin m → ℝ) => z.2 (e (β, z.1, l, j)) :=
    continuous_prod_of_discrete_left.2 fun i => continuous_apply (e (β, i, l, j))
  have hT (β) : Continuous fun z : (Fin m → ℝ) × Fin r × cube (k + 1) => T β z.1 z.2 :=
    continuous_selection.comp (f := fun z : (Fin m → ℝ) × Fin r × cube (k + 1) =>
      (fun l j => z.1 (e (β, z.2.1, l, j)), z.2.2.1)) (.prodMk (continuous_pi fun l =>
        continuous_pi fun j => (he β l j).comp (.prodMk (by fun_prop) continuous_fst))
          (by fun_prop))
  have hT' (β) : IsSemilinear {z : ((Fin m → ℝ) × (Fin X.ambientDim → ℝ)) ×
      (Fin X.ambientDim → ℝ) | ∃ y, (q y : Fin X.ambientDim → ℝ) = z.1.2 ∧ T β z.1.1 y = z.2} := by
    refine Eq.subst (Set.ext fun z => ?_) (IsSemilinear.exists_finite fun i =>
      ((((A.isPL_point i).isSemilinear_graph isCompact_Icc
        (isPolytope_cube _).isPolyhedron.isSemilinear).comp fun w => (w.2, w.1.1.2)).and
          ((isSemilinear_selection (Λ := Λ) (n := n)).comp fun w =>
            ((fun l j => w.1.1.1 (e (β, i, l, j)), w.2), w.1.2))).exists_snd)
    exact ⟨fun ⟨i, u, ⟨hu, h⟩, h'⟩ => ⟨(i, ⟨u, hu⟩), h, h'⟩,
      fun ⟨⟨i, u⟩, h, h'⟩ => ⟨i, u, ⟨u.2, h⟩, h'⟩⟩
  have hK : IsSemilinear (Icc (fun _ => -M) fun _ => M : Set (Fin m → ℝ)) := by
    let p (i : Fin m) : (Fin m → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj i).toAffineMap
    refine Eq.subst (Set.ext fun w => ?_) (IsSemilinear.forall_finite fun i =>
      ((isSemilinear_pos (.const ℝ _ (-M) - p i)).not.and
        (isSemilinear_pos (p i - .const ℝ _ M)).not))
    simp [p, Pi.le_def, forall_and]
  obtain ⟨f, hf, hfT⟩ := exists_isPLFamily_homeoParameters hq hs isCompact_Icc hK hT hT'
  refine ⟨m, _, f, isCompact_homeoParameters hq isCompact_Icc hT,
    isSemilinear_homeoParameters hK hT', hf, fun h hh => ?_⟩
  have hΛ (j : Λ) (u : cube (k + 1)) : ‖j.1 u‖ ≤ C :=
    hΛC _ (mem_iUnion_of_mem j (mem_image_of_mem _ u.2))
  choose v hv hvT using fun i => (hh i).1.exists_selection_eq (convex_Icc 0 1)
    (continuous_subtype_val.comp (h.isPL.continuous.comp (A.isPL_point i).continuous)) hB.le hC.le
      (fun u => hXB _ (Subtype.coe_prop _)) hΛ
  choose v' hv' hvT' using fun i => (hh i).2.exists_selection_eq (convex_Icc 0 1)
    (continuous_subtype_val.comp (h.toHomeomorph.symm.continuous.comp
      (A.isPL_point i).continuous)) hB.le hC.le (fun u => hXB _ (Subtype.coe_prop _)) hΛ
  let w (t : Fin m) : ℝ := (cond (e.symm t).1 v v') (e.symm t).2.1 (e.symm t).2.2.1 (e.symm t).2.2.2
  have hw (β i) : (fun l j => w (e (β, i, l, j))) = cond β v v' i := by simp [w]
  have h₁ (y) : T true w y = h (q y) := by
    simp only [T, hw]
    exact (hvT y.1 y.2).symm
  have h₂ (y) : T false w y = h.toHomeomorph.symm (q y) := by
    simp only [T, hw]
    exact (hvT' y.1 y.2).symm
  have hwM (t) : |w t| ≤ M := by
    simp only [w]
    cases (e.symm t).1
    exacts [hv' _ _ _, hv _ _ _]
  refine ⟨⟨w, mem_homeoParameters hs ⟨fun t => (abs_le.1 (hwM t)).1, fun t => (abs_le.1 (hwM t)).2⟩
    h₁ h₂⟩, DFunLike.ext _ _ fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hs x
  exact Subtype.ext ((hfT _ y).trans (h₁ y))

end PLBlob

end
