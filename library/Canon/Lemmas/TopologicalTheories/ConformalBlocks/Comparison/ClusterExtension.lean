/-
The extension of a comparison from spheres of boxes to all labelled spheres.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairSchur
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairSpheres

/-!
# From boxes to all labels

A comparison of two modular functors on the spheres of boxes extends to all labelled spheres: a
point with another label is replaced by the cluster of boxes of its dual, glued on, and the factor
of Schur's lemma does not depend on the point or the glueing.

## Main results

* `FarTopology.ConformalBlocks.exists_clusterExtension`: the extension.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- An injective first factor can be cancelled. -/
theorem eq_of_map_eq_map {K A B X Y : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [Nontrivial A] {S : A →ₗ[K] B} (hS : Function.Injective S) {f g : X →ₗ[K] Y}
    (h : TensorProduct.map S f = TensorProduct.map S g) : f = g := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  obtain ⟨ψ, hψ⟩ := exists_dual_ne_zero (K := K) ((map_ne_zero_iff S hS).2 ha₀)
  refine LinearMap.ext fun x => smul_right_injective Y hψ ?_
  simpa using congrArg ((TensorProduct.lid K Y).toLinearMap ∘ₗ ψ.rTensor Y)
    (LinearMap.congr_fun h (a₀ ⊗ₜ x))

variable {Λ : Type}

/-- The number of points whose label is not `β`. -/
def nonBox (β : Λ) (X : Labeled Λ) : ℕ :=
  Nat.card {x // X.label x ≠ β}

/-- Morphisms of labelled surfaces keep this number. -/
theorem nonBox_eq_of_hom {β : Λ} {X Y : Labeled Λ} (f : X ⟶ Y) : nonBox β X = nonBox β Y := by
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  let e : X.toMarkedSurface.points ≃ Y.toMarkedSurface.points :=
    φ.1.toEquiv.subtypeEquiv fun x => (φ.2.apply_mem_points_iff x).symm
  refine Nat.card_congr (e.subtypeEquiv fun x => ?_)
  rw [← f.preservesLabels φ hφ x]
  rfl

variable [LabelSet Λ] {β : Λ} {A B Z : Labeled Λ} {a : A.toMarkedSurface.points}
  {b : B.toMarkedSurface.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2)
      (sumInl A.toMarkedSurface B.toMarkedSurface a :
        (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (sumInr A.toMarkedSurface B.toMarkedSurface b :
        (A.toMarkedSurface.union B.toMarkedSurface).surface.carrier))}
  {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}

/-- The label of a point of the glued surface. -/
theorem IsPairLabelling.label_eq (h : IsPairLabelling G) (y : Z.toMarkedSurface.points)
    (x : (A.toMarkedSurface.union B.toMarkedSurface).points) (hx : G.collapse y = x) :
    Z.label y = (A.sum B).label x :=
  (G.label_collapse Z.label (A.label a) y x hx).symm.trans (h x)

/-- A point of the second surface other than the glued one lies under one of the glued surface,
with its label. -/
theorem IsPairLabelling.exists_point_inr (h : IsPairLabelling G) {x : B.toMarkedSurface.points}
    (hx : x ≠ b) :
    ∃ y : Z.toMarkedSurface.points, G.collapse y = Sum.inr x.1 ∧ Z.label y = B.label x := by
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq (sumInr _ _ x)
    (fun e => Sum.inr_ne_inl (congrArg Subtype.val e))
    (fun e => hx (Subtype.ext (Sum.inr_injective (congrArg Subtype.val e))))
  exact ⟨y, hy, h.label_eq y _ hy⟩

/-- A point of the first surface other than the glued one lies under one of the glued surface,
with its label. -/
theorem IsPairLabelling.exists_point_inl (h : IsPairLabelling G) {x : A.toMarkedSurface.points}
    (hx : x ≠ a) :
    ∃ y : Z.toMarkedSurface.points, G.collapse y = Sum.inl x.1 ∧ Z.label y = A.label x := by
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq (sumInl _ _ x)
    (fun e => hx (Subtype.ext (Sum.inl_injective (congrArg Subtype.val e))))
    (fun e => Sum.inl_ne_inr (congrArg Subtype.val e))
  exact ⟨y, hy, h.label_eq y _ hy⟩

/-- Glueing a sphere of boxes at a point without a box takes this point away from the count. -/
theorem nonBox_of_pair (h : IsPairLabelling G) (hA : ∀ x, x ≠ a → A.label x = β)
    (hb : B.label b ≠ β) : nonBox β Z + 1 = nonBox β B := by
  classical
  let T := {x : B.toMarkedSurface.points // B.label x ≠ β ∧ x ≠ b}
  let F : T → {y : Z.toMarkedSurface.points // Z.label y ≠ β} := fun x =>
    ⟨(h.exists_point_inr x.2.2).choose, by
      rw [(h.exists_point_inr x.2.2).choose_spec.2]
      exact x.2.1⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x x' e => Subtype.ext (Subtype.ext (Sum.inr_injective
      (α := A.toMarkedSurface.surface.carrier) ?_)), fun ⟨y, hy⟩ => ?_⟩
    · exact ((h.exists_point_inr x.2.2).choose_spec.1.symm.trans
        (congrArg (fun z => G.collapse (z : _).1.1) e)).trans
          (h.exists_point_inr x'.2.2).choose_spec.1
    · obtain ⟨hys, hyS⟩ := (G.mem_points_iff y).1 y.2
      have hmem := G.bijOn_collapse.mapsTo hys
      have hl : Z.label y = (A.sum B).label ⟨G.collapse y, hyS⟩ := h.label_eq y _ rfl
      generalize hg : G.collapse y = s at hyS hmem hl
      rcases s with u | u
      · exact absurd (hl.trans (hA ⟨u, Finset.inl_mem_disjSum.1 hyS⟩ fun e => hmem
          (Or.inl (congrArg Sum.inl (congrArg Subtype.val e))))) hy
      · have hu : (⟨u, Finset.inr_mem_disjSum.1 hyS⟩ : B.toMarkedSurface.points) ≠ b := fun e =>
          hmem (Or.inr (congrArg Sum.inr (congrArg Subtype.val e)))
        have hlab : B.label ⟨u, Finset.inr_mem_disjSum.1 hyS⟩ ≠ β := fun e => hy (hl.trans e)
        refine ⟨⟨_, hlab, hu⟩, Subtype.ext (Subtype.ext (G.bijOn_collapse.injOn
          ((G.mem_points_iff _).1 (F ⟨_, hlab, hu⟩).1.2).1 hys ?_))⟩
        exact (h.exists_point_inr hu).choose_spec.1.trans hg.symm
  have hZ : nonBox β Z = Nat.card T := (Nat.card_congr (Equiv.ofBijective F hF)).symm
  have hT : Nat.card T =
      (({x | B.label x ≠ β} : Finset B.toMarkedSurface.points).erase b).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [and_comm]
  rw [hZ, hT, nonBox, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.card_erase_add_one (by simpa using hb)

variable [Finite Λ] {V W : BordismB.ModularFunctor Λ}

/-- A comparison of the spheres with at most `r` points without a box, compatible with the
glueing of clusters. -/
structure IsClusterExtension (D : BoxData V W β) (r : ℕ)
    (J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X) : Prop where
  /-- The maps are bijective. -/
  bijective : ∀ X, IsSphere X.toMarkedSurface → nonBox β X ≤ r → Function.Bijective (J X)
  /-- The maps are natural. -/
  natural : ∀ (X Y : Labeled Λ) (f : X ⟶ Y), IsSphere X.toMarkedSurface →
    IsSphere Y.toMarkedSurface → nonBox β X ≤ r → ∀ x, J Y (V.map f x) = W.map f (J X x)
  /-- On spheres of boxes they are the given comparison. -/
  base : ∀ X, IsAllBox β X → J X = D.base X
  /-- They commute with the glueing of clusters. -/
  cluster : ∀ (μ : Λ) (X Z : Labeled Λ) (b : X.toMarkedSurface.points)
    (c : Module.RaySpace (TangentSpace (𝓡 2)
        (sumInl (D.cluster μ).toMarkedSurface X.toMarkedSurface (D.point μ) :
          ((D.cluster μ).toMarkedSurface.union X.toMarkedSurface).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (sumInr (D.cluster μ).toMarkedSurface X.toMarkedSurface b :
          ((D.cluster μ).toMarkedSurface.union X.toMarkedSurface).surface.carrier)))
    (G : ((D.cluster μ).toMarkedSurface.union X.toMarkedSurface).Glueing
      (sumInl _ _ (D.point μ)) (sumInr _ _ b) c Z.toMarkedSurface)
    (h : IsPairLabelling G), IsSphere X.toMarkedSurface → IsSphere Z.toMarkedSurface →
    X.label b ≠ β → nonBox β X ≤ r → IsPairCompatible h 1 (D.clusterMap μ) (J X) (J Z)

variable (hV : HasSymmetricUnion V) (hW : HasSymmetricUnion W) (D : BoxData V W β)

/-- Morphisms carry one factor to the other. -/
theorem factor_natural {r : ℕ} {J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X}
    (hJ : IsClusterExtension D r J) {μ : Λ} {X X' Z Z' : Labeled Λ}
    {b : X.toMarkedSurface.points} {b' : X'.toMarkedSurface.points} {c : _} {c' : _}
    {G : ((D.cluster μ).toMarkedSurface.union X.toMarkedSurface).Glueing
      (sumInl _ _ (D.point μ)) (sumInr _ _ b) c Z.toMarkedSurface}
    {G' : ((D.cluster μ).toMarkedSurface.union X'.toMarkedSurface).Glueing
      (sumInl _ _ (D.point μ)) (sumInr _ _ b') c' Z'.toMarkedSurface}
    (h : IsPairLabelling G) (h' : IsPairLabelling G') (hZ : IsSphere Z.toMarkedSurface)
    (hZ' : IsSphere Z'.toMarkedSurface) (hr : nonBox β Z ≤ r) (f : X ⟶ X')
    (hf : MapsPoint f b b') {T : V.obj X →ₗ[ℂ] W.obj X} {T' : V.obj X' →ₗ[ℂ] W.obj X'}
    (hT : IsPairCompatible h 1 (D.clusterMap μ) T (J Z))
    (hT' : IsPairCompatible h' 1 (D.clusterMap μ) T' (J Z')) (x : V.obj X) :
    T' (V.map f x) = W.map f (T x) := by
  have := D.nontrivial μ
  obtain ⟨k, hk⟩ := exists_gluedHom h h' (𝟙 _) f (mapsPoint_id _ _) hf
  refine LinearMap.congr_fun (eq_of_map_eq_map (D.bijective μ).injective
    (f := T' ∘ₗ (V.map f).hom.hom) (g := (W.map f).hom.hom ∘ₗ T) ?_) x
  refine TensorProduct.ext' fun u y => ?_
  obtain ⟨z, hz⟩ := surjective_pairComponent (V := V) h (u ⊗ₜ y)
  have e := hT' (V.map k z)
  rw [hJ.natural Z Z' k hZ hZ' hr, pairComponent_natural h h' (𝟙 _) f k rfl hk,
    pairComponent_natural h h' (𝟙 _) f k rfl hk, hT z, hz, one_smul, one_smul] at e
  simpa using e.symm

include hV hW in
/-- Two factors of one surface agree, whatever the points and the glueings. -/
theorem factor_unique {r : ℕ} {J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X}
    (hJ : IsClusterExtension D r J) {μ μ' : Λ} {X Z Z' : Labeled Λ}
    (hX : IsSphere X.toMarkedSurface) (hr : nonBox β X ≤ r + 1)
    {b b' : X.toMarkedSurface.points} {c : _} {c' : _}
    {G : ((D.cluster μ).toMarkedSurface.union X.toMarkedSurface).Glueing
      (sumInl _ _ (D.point μ)) (sumInr _ _ b) c Z.toMarkedSurface}
    {G' : ((D.cluster μ').toMarkedSurface.union X.toMarkedSurface).Glueing
      (sumInl _ _ (D.point μ')) (sumInr _ _ b') c' Z'.toMarkedSurface}
    (h : IsPairLabelling G) (h' : IsPairLabelling G') (hZ : IsSphere Z.toMarkedSurface)
    (hZ' : IsSphere Z'.toMarkedSurface) (hb : X.label b ≠ β) (hb' : X.label b' ≠ β)
    {T T' : V.obj X →ₗ[ℂ] W.obj X}
    (hT : IsPairCompatible h 1 (D.clusterMap μ) T (J Z))
    (hT' : IsPairCompatible h' 1 (D.clusterMap μ') T' (J Z')) : T = T' := by
  have hlZ := nonBox_of_pair h (D.isBoxy μ).2 hb
  have hlZ' := nonBox_of_pair h' (D.isBoxy μ').2 hb'
  by_cases hbb : b = b'
  · subst hbb
    obtain rfl : μ = μ' := by
      have h1 := h.label_right.symm.trans h'.label_right
      rw [D.label_point, D.label_point] at h1
      rw [← LabelSet.dual_dual μ, h1, LabelSet.dual_dual]
    refine LinearMap.ext fun x => ?_
    have e := factor_natural D hJ h h' hZ hZ' (by omega) (𝟙 X) (mapsPoint_id X b) hT hT' x
    rw [V.map_id, W.map_id] at e
    exact e.symm
  · obtain ⟨i₁, hi₁, hli₁⟩ := h.exists_point_inr (x := b') (Ne.symm hbb)
    obtain ⟨i₂, hi₂, hli₂⟩ := h'.exists_point_inr (x := b) hbb
    obtain ⟨Y, c₂, d₁, G₂, k₂, H₂, k₁, hY, hid⟩ :=
      exists_pairComponent_leftComm (D.isBoxy μ).1 (D.isBoxy μ').1 hX hbb h h' hi₁ hi₂
    have hl₂ : Z'.label i₂ ≠ β := by rw [hli₂]; exact hb
    have hl₁ : Z.label i₁ ≠ β := by rw [hli₁]; exact hb'
    have e₂ := hJ.cluster μ Z' Y i₂ c₂ G₂ k₂ hZ' hY hl₂ (by omega)
    have e₁ := hJ.cluster μ' Z Y i₁ d₁ H₂ k₁ hZ hY hl₁ (by omega)
    have := D.nontrivial μ
    have := D.nontrivial μ'
    refine eq_of_map_eq_map (D.bijective μ').injective (eq_of_map_eq_map (D.bijective μ).injective
      (f := TensorProduct.map (D.clusterMap μ') T) (g := TensorProduct.map (D.clusterMap μ') T') ?_)
    refine LinearMap.ext fun w => ?_
    obtain ⟨y, hy⟩ : ∃ y, TensorProduct.map LinearMap.id (pairComponent V h')
        (pairComponent V k₂ y) = w := by
      obtain ⟨w', hw'⟩ := TensorProduct.map_surjective
        (show Function.Surjective (LinearMap.id (R := ℂ) (M := V.obj (D.cluster μ))) from
          Function.surjective_id)
        (surjective_pairComponent (V := V) h') w
      obtain ⟨y, hy⟩ := surjective_pairComponent (V := V) k₂ w'
      exact ⟨y, by rw [hy]; exact hw'⟩
    have key := hid W hW (J Y y)
    rw [e₂ y, e₁ y, one_smul, one_smul] at key
    have c1 : ∀ v, TensorProduct.map LinearMap.id (pairComponent W h)
        (TensorProduct.map (D.clusterMap μ') (J Z) v) =
        TensorProduct.map (D.clusterMap μ') (TensorProduct.map (D.clusterMap μ) T)
          (TensorProduct.map LinearMap.id (pairComponent V h) v) := fun v => by
      induction v with
      | zero => simp
      | tmul u x => simp only [TensorProduct.map_tmul, LinearMap.id_apply]; rw [hT x, one_smul]
      | add u v h1 h2 => simp only [map_add, h1, h2]
    have c2 : ∀ v, TensorProduct.map LinearMap.id (pairComponent W h')
        (TensorProduct.map (D.clusterMap μ) (J Z') v) =
        TensorProduct.map (D.clusterMap μ) (TensorProduct.map (D.clusterMap μ') T')
          (TensorProduct.map LinearMap.id (pairComponent V h') v) := fun v => by
      induction v with
      | zero => simp
      | tmul u x => simp only [TensorProduct.map_tmul, LinearMap.id_apply]; rw [hT' x, one_smul]
      | add u v h1 h2 => simp only [map_add, h1, h2]
    have c3 : ∀ v, TensorProduct.leftComm ℂ _ _ _
        (TensorProduct.map (D.clusterMap μ') (TensorProduct.map (D.clusterMap μ) T) v) =
        TensorProduct.map (D.clusterMap μ) (TensorProduct.map (D.clusterMap μ') T)
          (TensorProduct.leftComm ℂ _ _ _ v) := fun v => by
      induction v with
      | zero => simp
      | tmul u x =>
        induction x with
        | zero => simp
        | tmul p q => simp
        | add p q h1 h2 => simp only [TensorProduct.tmul_add, map_add, h1, h2]
      | add u v h1 h2 => simp only [map_add, h1, h2]
    rw [c1, c3, hid V hV y, c2, hy] at key
    exact key

include hV hW in
/-- One more point without a box. -/
theorem exists_clusterExtension_succ {r : ℕ} {J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X}
    (hJ : IsClusterExtension D r J) :
    ∃ J', IsClusterExtension D (r + 1) J' ∧ ∀ X, nonBox β X ≤ r → J' X = J X := by
  classical
  -- a factor for every surface of the new level
  have hex : ∀ X : Labeled Λ, IsSphere X.toMarkedSurface → nonBox β X = r + 1 →
      ∃ T : V.obj X →ₗ[ℂ] W.obj X, Function.Bijective T ∧
        ∀ (μ : Λ) (Z : Labeled Λ) (b : X.toMarkedSurface.points) (c : _)
          (G : ((D.cluster μ).toMarkedSurface.union X.toMarkedSurface).Glueing
            (sumInl _ _ (D.point μ)) (sumInr _ _ b) c Z.toMarkedSurface) (h : IsPairLabelling G),
          IsSphere Z.toMarkedSurface → X.label b ≠ β →
          IsPairCompatible h 1 (D.clusterMap μ) T (J Z) := by
    intro X hX hr
    obtain ⟨⟨b₀, hb₀⟩⟩ : Nonempty {x // X.label x ≠ β} := Nat.card_pos_iff.1 (by
      show 0 < nonBox β X
      omega) |>.1
    have factor : ∀ (μ : Λ) (Z : Labeled Λ) (b : X.toMarkedSurface.points) (c : _)
        (G : ((D.cluster μ).toMarkedSurface.union X.toMarkedSurface).Glueing
          (sumInl _ _ (D.point μ)) (sumInr _ _ b) c Z.toMarkedSurface) (h : IsPairLabelling G),
        IsSphere Z.toMarkedSurface → X.label b ≠ β →
        ∃ T, IsPairCompatible h 1 (D.clusterMap μ) T (J Z) ∧ Function.Bijective T := by
      intro μ Z b c G h hZ hb
      have hl := nonBox_of_pair h (D.isBoxy μ).2 hb
      have := D.nontrivial μ
      obtain ⟨T, hT, hTb⟩ := exists_isPairCompatible D h (D.isBoxy μ) (D.clusterMap μ)
        (D.bijective μ) (D.commutes μ) (J Z) (fun k => hJ.natural Z Z k hZ hZ (by omega))
      exact ⟨T, hT, hTb (hJ.bijective Z hZ (by omega))⟩
    obtain ⟨Z₀, c₀, G₀, h₀, hZ₀⟩ :=
      exists_isPairLabelling (D.cluster (LabelSet.dual (X.label b₀))) X
      (D.isBoxy _).1 hX (D.point _) b₀ (by rw [D.label_point, LabelSet.dual_dual])
    obtain ⟨T₀, hT₀, hT₀b⟩ := factor _ Z₀ b₀ c₀ G₀ h₀ hZ₀ hb₀
    refine ⟨T₀, hT₀b, fun μ Z b c G h hZ hb => ?_⟩
    obtain ⟨T, hT, -⟩ := factor μ Z b c G h hZ hb
    rwa [factor_unique hV hW D hJ hX hr.le h₀ h hZ₀ hZ hb₀ hb hT₀ hT]
  let J' : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X := fun X =>
    if hX : IsSphere X.toMarkedSurface ∧ nonBox β X = r + 1 then (hex X hX.1 hX.2).choose else J X
  have hold : ∀ X, nonBox β X ≤ r → J' X = J X := fun X hX => dif_neg fun h => by omega
  have hnew : ∀ X (hX : IsSphere X.toMarkedSurface) (h : nonBox β X = r + 1),
      J' X = (hex X hX h).choose := fun X hX h => dif_pos (⟨hX, h⟩ : _ ∧ _)
  refine ⟨J', ⟨fun X hX hr => ?_, fun X Y f hX hY hr x => ?_, fun X hX => ?_,
    fun μ X Z b c G h hX hZ hb hr => ?_⟩, hold⟩
  · rcases Nat.lt_or_eq_of_le hr with hr | hr
    · rw [hold X (by omega)]
      exact hJ.bijective X hX (by omega)
    · rw [hnew X hX hr]
      exact (hex X hX hr).choose_spec.1
  · have hXY := nonBox_eq_of_hom (β := β) f
    rcases Nat.lt_or_eq_of_le hr with hr | hr
    · rw [hold X (by omega), hold Y (by omega)]
      exact hJ.natural X Y f hX hY (by omega) x
    rw [hnew X hX hr, hnew Y hY (hXY ▸ hr)]
    obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
    obtain ⟨⟨b, hb⟩⟩ : Nonempty {x // X.label x ≠ β} := Nat.card_pos_iff.1 (by
      show 0 < nonBox β X
      omega) |>.1
    let b' : Y.toMarkedSurface.points := ⟨φ.1 b, (φ.2.apply_mem_points_iff b).2 b.2⟩
    have hb' : Y.label b' = X.label b := f.preservesLabels φ hφ b
    obtain ⟨Z, c, G, h, hZ⟩ := exists_isPairLabelling (D.cluster (LabelSet.dual (X.label b))) X
      (D.isBoxy _).1 hX (D.point _) b (by rw [D.label_point, LabelSet.dual_dual])
    obtain ⟨Z', c', G', h', hZ'⟩ := exists_isPairLabelling (D.cluster (LabelSet.dual (X.label b))) Y
      (D.isBoxy _).1 hY (D.point _) b' (by rw [D.label_point, LabelSet.dual_dual, hb'])
    have hl := nonBox_of_pair h (D.isBoxy _).2 hb
    exact factor_natural D hJ h h' hZ hZ' (by omega) f (mapsPoint_of_mk φ hφ rfl)
      ((hex X hX hr).choose_spec.2 _ Z b c G h hZ hb)
      ((hex Y hY (hXY ▸ hr)).choose_spec.2 _ Z' b' c' G' h' hZ' (hb' ▸ hb)) x
  · have h0 : nonBox β X = 0 := by
      have : IsEmpty {x // X.label x ≠ β} := ⟨fun x => x.2 (hX.2 x.1)⟩
      exact Nat.card_of_isEmpty
    rw [hold X (by omega), hJ.base X hX]
  · have hl := nonBox_of_pair h (D.isBoxy μ).2 hb
    rw [hold Z (by omega)]
    rcases Nat.lt_or_eq_of_le hr with hr | hr
    · rw [hold X (by omega)]
      exact hJ.cluster μ X Z b c G h hX hZ hb (by omega)
    · rw [hnew X hX hr]
      exact (hex X hX hr).choose_spec.2 μ Z b c G h hZ hb

include hV hW in
/-- **The comparison extends to all labels**, natural, bijective and compatible with the glueing
of clusters. -/
theorem exists_clusterExtension :
    ∃ J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X, ∀ r, IsClusterExtension D r J := by
  classical
  have hbox : ∀ X : Labeled Λ, IsSphere X.toMarkedSurface → nonBox β X ≤ 0 → IsAllBox β X :=
    fun X hX h => ⟨hX, fun x => by
      by_contra hx
      have : Nonempty {x // X.label x ≠ β} := ⟨⟨x, hx⟩⟩
      have h0 : 0 < nonBox β X := Nat.card_pos
      omega⟩
  have h₀ : IsClusterExtension D 0 D.base :=
    ⟨fun X hX h => D.base_bijective X (hbox X hX h),
      fun X Y f hX hY h x => D.base_natural X Y f (hbox X hX h)
        (hbox Y hY (nonBox_eq_of_hom (β := β) f ▸ h)) x,
      fun _ _ => rfl,
      fun μ X Z b c G h hX hZ hb hr => absurd ((hbox X hX hr).2 b) hb⟩
  have step := fun (k : ℕ) (J : {J // IsClusterExtension D k J}) =>
    exists_clusterExtension_succ hV hW D J.2
  let seq : ∀ k, {J // IsClusterExtension D k J} := fun k =>
    Nat.rec ⟨D.base, h₀⟩ (fun k J => ⟨(step k J).choose, (step k J).choose_spec.1⟩) k
  have hseq : ∀ j m, j ≤ m → ∀ X, nonBox β X ≤ j → (seq m).1 X = (seq j).1 X := by
    intro j m h
    induction h with
    | refl => exact fun _ _ => rfl
    | @step m hjm ih =>
      exact fun X hX => ((step m (seq m)).choose_spec.2 X (le_trans hX hjm)).trans (ih X hX)
  refine ⟨fun X => (seq (nonBox β X)).1 X, fun r => ?_⟩
  have e : ∀ X, nonBox β X ≤ r → (seq (nonBox β X)).1 X = (seq r).1 X := fun X hX =>
    (hseq _ r hX X le_rfl).symm
  refine ⟨fun X hX hr => (seq _).2.bijective X hX le_rfl, fun X Y f hX hY hr x => ?_,
    fun X hX => (seq _).2.base X hX, fun μ X Z b c G h hX hZ hb hr => ?_⟩
  · show (seq _).1 Y _ = W.map f ((seq _).1 X x)
    rw [e X hr, e Y (nonBox_eq_of_hom (β := β) f ▸ hr)]
    exact (seq r).2.natural X Y f hX hY hr x
  · have hl := nonBox_of_pair h (D.isBoxy μ).2 hb
    show IsPairCompatible h 1 _ ((seq _).1 X) ((seq _).1 Z)
    rw [e X hr, e Z (by omega)]
    exact (seq r).2.cluster μ X Z b c G h hX hZ hb hr

end FarTopology.ConformalBlocks
