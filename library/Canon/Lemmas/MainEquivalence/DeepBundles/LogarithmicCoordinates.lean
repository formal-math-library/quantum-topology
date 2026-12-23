import Canon.Lemmas.MainEquivalence.DeepBundles.RadicalScaling
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedCoordinates
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedLogarithm

/-!
# Logarithmic coordinates of a twisted unipotent radical

Let `l` be a cocharacter of a torus in an affine group over a field of characteristic zero. The
logarithms of the points of the unipotent radical of the attractor, twisted by a torsor under the
centraliser of `l`, are triangular coordinates. The coordinates at the generators of one level of
`l` are the sections of a bundle.

## Main results

* `MainEquivalence.exists_twistedCoordinates`
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {T : CharacterAction k H X} {l : X →+ ℤ} {B : Type u} [CommRing B] [Algebra k B]
  {V : AffineTorsor k (H ⧸ fixedIdeal T l) B} {I : Type*} [Fintype I]
  {G : Generators (k := k) (restrictAction (isStable_unipotentIdeal T l)).grading I}
  {c : I → I → H ⧸ fixedIdeal T l}

variable (G) in
/-- The generators of a level. -/
def levelEquiv (d : ℤ) : Fin (Fintype.card {i // l (G.degree i) = d}) ≃ {i // l (G.degree i) = d} :=
  (Fintype.equivFin _).symm

/-- Sums over the generators of a level. -/
theorem sum_levelEquiv {M : Type*} [AddCommMonoid M] (d : ℤ) {f : I → M}
    (hf : ∀ i, l (G.degree i) ≠ d → f i = 0) : ∑ a, f (levelEquiv G d a) = ∑ i, f i := by
  rw [(levelEquiv G d).sum_comp fun i : {i // l (G.degree i) = d} ↦ f i,
    ← Finset.sum_subtype (Finset.univ.filter fun i ↦ l (G.degree i) = d) (by simp),
    Finset.sum_filter_of_ne fun i _ hi ↦ not_not.1 fun h ↦ hi (hf i h)]

/-- The entries of a matrix at the generators of a level. -/
def levelMatrix (G : Generators (k := k) (restrictAction (isStable_unipotentIdeal T l)).grading I)
    (c : I → I → H ⧸ fixedIdeal T l) (d : ℤ) (a b : Fin (Fintype.card {i // l (G.degree i) = d})) :
    H ⧸ fixedIdeal T l :=
  c (levelEquiv G d a) (levelEquiv G d b)

variable [CharZero k] [DecidableEq X]

/-- The logarithm of a point of the twisted radical at the generators of a level. -/
def IsAdjointMatrix.levelRows (hc : IsAdjointMatrix G c)
    (h₀ : ∀ i j, l (G.degree i) ≠ l (G.degree j) → c i j = 0)
    (g : radicalPoints V) (d : ℤ) : V.rows (levelMatrix G c d) :=
  ⟨fun a ↦ ((isPositiveGrading_unipotent T l).log (unipotentPart g) : _ →ₗ[k] V)
    (G.elem (levelEquiv G d a)), by
      refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun b ↦ ?_
      refine ((hc.mem_radicalPoints_iff.1 (by rw [comap_unipotentPart]; exact g.2)) _).trans ?_
      refine (sum_levelEquiv d fun i hi ↦ ?_).symm
      rw [h₀ i _ (by rw [(levelEquiv G d b).2]; exact hi), TensorProduct.tmul_zero]⟩

/-- The logarithm of a point of the twisted radical at a generator. -/
theorem IsAdjointMatrix.levelRows_apply (hc : IsAdjointMatrix G c)
    (h₀ : ∀ i j, l (G.degree i) ≠ l (G.degree j) → c i j = 0)
    (g : radicalPoints V) {d : ℤ} (i : {i // l (G.degree i) = d}) :
    (hc.levelRows h₀ g d : _ → V) ((levelEquiv G d).symm i) =
      ((isPositiveGrading_unipotent T l).log (unipotentPart g) : _ →ₗ[k] V) (G.elem i) := by
  change (_ : _ →ₗ[k] V) (G.elem (levelEquiv G d _)) = _
  rw [Equiv.apply_symm_apply]

/-- The logarithms of the points of the twisted radical are triangular coordinates. -/
theorem IsAdjointMatrix.isTriangular_levelRows (hc : IsAdjointMatrix G c)
    (h₀ : ∀ i j, l (G.degree i) ≠ l (G.degree j) → c i j = 0) :
    IsTriangular (fun d : Set.range fun i ↦ l (G.degree i) ↦ d.1.toNat)
      fun (g : radicalPoints V) d ↦ hc.levelRows h₀ g d := by
  have hA := isPositiveGrading_unipotent T l
  have hag {d : ℤ} {g g' : radicalPoints V}
      (h : ∀ e : Set.range fun i ↦ l (G.degree i), e.1.toNat < d.toNat →
        hc.levelRows h₀ g e = hc.levelRows h₀ g' e) :
      G.Agree (deg := l) d (unipotentPart g) (unipotentPart g') :=
    (G.agree_iff_log hA).2 fun i hi ↦ by
      have := G.zero_lt_deg_degree hA i
      rw [← hc.levelRows_apply h₀ g ⟨i, rfl⟩, ← hc.levelRows_apply h₀ g' ⟨i, rfl⟩,
        h ⟨_, i, rfl⟩ (by dsimp only; omega)]
  refine ⟨⟨fun g g' h ↦ ?_, fun v ↦ ?_⟩, ?_, fun {d g g' h h'} hg hh ↦ ?_⟩
  · refine Subtype.ext ?_
    rw [← comap_unipotentPart g, ← comap_unipotentPart g', (G.bijective_log hA).injective
      (a₁ := unipotentPart g) (a₂ := unipotentPart g') (funext fun i ↦ ?_)]
    rw [← hc.levelRows_apply h₀ g ⟨i, rfl⟩, ← hc.levelRows_apply h₀ g' ⟨i, rfl⟩]
    exact congrFun (congrArg Subtype.val (congrFun h ⟨_, i, rfl⟩)) _
  · obtain ⟨u, hu⟩ := (G.bijective_log hA).surjective fun i ↦
      (v ⟨_, i, rfl⟩ : _ → V) ((levelEquiv G _).symm ⟨i, rfl⟩)
    have hv (d : Set.range fun i ↦ l (G.degree i)) (i : {i // l (G.degree i) = d}) :
        ((hA.log u : _ →ₗ[k] V) (G.elem i)) = (v d : _ → V) ((levelEquiv G d).symm i) := by
      obtain ⟨d, hd⟩ := d
      obtain ⟨i, hi : l (G.degree i) = d⟩ := i
      subst hi
      exact congrFun hu i
    have hu' : Points.comap (inclusionHom (k := k) (attractorIdeal_le_unipotentIdeal T l)) u ∈
        radicalPoints V := hc.mem_radicalPoints_iff.2 fun j ↦ by
        have h := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (v ⟨_, j, rfl⟩).2
          ((levelEquiv G _).symm ⟨j, rfl⟩)
        rw [hv ⟨_, j, rfl⟩ ⟨j, rfl⟩, h]
        refine Eq.trans ?_ (sum_levelEquiv (G := G) (l (G.degree j)) fun i hi ↦ by
          rw [h₀ i j hi, TensorProduct.tmul_zero])
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hv ⟨_, j, rfl⟩, levelMatrix, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    refine ⟨⟨_, hu'⟩, funext fun d ↦ Subtype.ext (funext fun a ↦ ?_)⟩
    obtain ⟨i, rfl⟩ := (levelEquiv G d).symm.surjective a
    rw [hc.levelRows_apply, ← hv, show unipotentPart ⟨_, hu'⟩ = u from
      injective_comap_unipotent (comap_unipotentPart _)]
  · refine funext fun d ↦ Subtype.ext (funext fun a ↦ ?_)
    have h : hA.log (unipotentPart (1 : radicalPoints V)) = 0 := by rw [map_one, hA.log_one]
    exact congrArg (fun D : tangentSpace k (H ⧸ unipotentIdeal T l) V ↦
      D.1 (G.elem (levelEquiv G d a))) h
  · refine Subtype.ext (funext fun a ↦ ?_)
    have hd := (levelEquiv G d a).2
    have h₁ := G.log_mul_sub_log_mul hA (i := levelEquiv G d a) (by rw [hd]; exact hag hg)
      (by rw [hd]; exact hag hh)
    rw [← map_mul, ← map_mul] at h₁
    exact h₁

/-- Conjugation by a point of the one-parameter group scales the logarithms. -/
theorem IsAdjointMatrix.levelRows_eq_smul {φ : H →ₐc[k] AddMonoidAlgebra k X}
    {G : Generators (k := k) (restrictAction (isStable_unipotentIdeal (innerAction φ) l)).grading I}
    {c : I → I → H ⧸ fixedIdeal (innerAction φ) l} (hc : IsAdjointMatrix G c)
    (h₀ : ∀ i j, l (G.degree i) ≠ l (G.degree j) → c i j = 0)
    {V : AffineTorsor k (H ⧸ fixedIdeal (innerAction φ) l) B} (t : Bˣ) {g g' : radicalPoints V}
    (h : Points.comap (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l))
      (centralTorusPoint φ l (Units.map (algebraMap B V : B →* V) t)⁻¹) * g' =
        g * Points.comap (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l))
          (centralTorusPoint φ l (Units.map (algebraMap B V : B →* V) t)⁻¹)) (d : ℤ) :
    hc.levelRows h₀ g' d = (↑(t ^ d) : B) • hc.levelRows h₀ g d := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨i, rfl⟩ := (levelEquiv G d).symm.surjective a
  rw [hc.levelRows_apply, unipotentPart_eq_act _ h, log_act _ _ _ _ (G.elem_mem i),
    Submodule.coe_smul, Pi.smul_apply, hc.levelRows_apply, Algebra.smul_def, mul_comm,
    characterValue_apply, i.2, ← map_zpow]
  rfl

omit [DecidableEq X] in
/-- **The points of a twisted unipotent radical have coordinates**: their logarithms, by the levels
of the one-parameter group, whose points scale them. -/
theorem exists_twistedCoordinates [Algebra.FiniteType k H] (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (l : X →+ ℤ) : ∃ 𝒞 : TwistedCoordinates (inclusionHom (k := k)
      (attractorIdeal_le_fixedIdeal (innerAction φ) l)) (leviHom (innerAction φ) l),
    ∀ {B : Type u} [CommRing B] [Algebra k B]
      {V : AffineTorsor k (H ⧸ fixedIdeal (innerAction φ) l) B} (t : Bˣ) {g g' : radicalPoints V},
      Points.comap (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l))
        (centralTorusPoint φ l (Units.map (algebraMap B V : B →* V) t)⁻¹) * g' =
          g * Points.comap (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l))
            (centralTorusPoint φ l (Units.map (algebraMap B V : B →* V) t)⁻¹) →
      ∀ d, 𝒞.coord V g' d = (↑(t ^ 𝒞.weight d) : B) • 𝒞.coord V g d := by
  classical
  have hA := isPositiveGrading_unipotent (innerAction φ) l
  obtain ⟨I, ⟨G⟩⟩ := exists_generators
    (restrictAction (isStable_unipotentIdeal (innerAction φ) l)).grading
  have : Algebra.FiniteType k (H ⧸ unipotentIdeal (innerAction φ) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Finite I := G.finite hA
  have := Fintype.ofFinite I
  obtain ⟨c, hc, h₁, h₂, h₀⟩ := exists_isAdjointMatrix G
  have key {B : Type u} [CommRing B] [Algebra k B]
      {V : AffineTorsor k (H ⧸ fixedIdeal (innerAction φ) l) B} (t : Bˣ) {g g' : radicalPoints V}
      (h : Points.comap (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l))
        (centralTorusPoint φ l (Units.map (algebraMap B V : B →* V) t)⁻¹) * g' =
          g * Points.comap (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l))
            (centralTorusPoint φ l (Units.map (algebraMap B V : B →* V) t)⁻¹))
      (d : Set.range fun i ↦ l (G.degree i)) :
      hc.levelRows h₀ g' d = (↑(t ^ d.1.toNat) : B) • hc.levelRows h₀ g d := by
    have hd : ((d.1.toNat : ℕ) : ℤ) = d := by
      obtain ⟨_, i, rfl⟩ := d
      exact Int.toNat_of_nonneg (G.zero_lt_deg_degree hA i).le
    rw [← zpow_natCast, hd]
    exact hc.levelRows_eq_smul h₀ t h d
  exact ⟨{
    Level := Set.range fun i ↦ l (G.degree i)
    finite := inferInstance
    weight d := d.1.toNat
    weight_pos := by
      rintro ⟨_, i, rfl⟩
      have := G.zero_lt_deg_degree hA i
      dsimp only
      omega
    rank d := Fintype.card {i // l (G.degree i) = d}
    matrix d := levelMatrix G c d
    isComatrix d := by
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
      · rw [levelMatrix, h₁]
        refine (sum_levelEquiv d.1 fun i hi ↦ ?_).symm
        rw [h₀ _ i (by rw [(levelEquiv G d a).2]; exact hi.symm), TensorProduct.zero_tmul]
      · rw [levelMatrix, h₂]
        simp only [Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq]
    coord V g d := hc.levelRows h₀ g d
    isTriangular V := hc.isTriangular_levelRows h₀
    coord_mapTwisted φ g d := by
      refine Subtype.ext (funext fun a ↦ ?_)
      change (_ : _ →ₗ[k] _) (G.elem _) = φ.toAlgHom ((_ : _ →ₗ[k] _) (G.elem _))
      rw [unipotentPart_mapTwisted, hA.log_pointsMap]
      rfl
    exists_scaling {C A} _ _ E t := by
      obtain ⟨z, hz⟩ := (isCentralPoint_centralTorusPoint φ l t⁻¹).exists_familyHom E
        (i := inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l))
        (r := leviHom (innerAction φ) l)
      refine ⟨z, fun g d ↦ ?_⟩
      let ι : A →ₐ[k] A ⊗[k] C.A := Algebra.TensorProduct.includeLeft
      refine (key (V := E.P) (Units.map (ι : A →* A ⊗[k] C.A) t) ?_ d).trans
        (congrArg (· • hc.levelRows h₀ g d) ?_)
      · have h := hz g
        rw [pointsMap_centralTorusPoint, map_inv] at h
        exact h
      · rw [← map_pow]
        rfl }, key⟩

omit [DecidableEq X] in
/-- The points of a twisted unipotent radical have coordinates. -/
theorem nonempty_twistedCoordinates [Algebra.FiniteType k H] (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (l : X →+ ℤ) : Nonempty (TwistedCoordinates (inclusionHom (k := k)
      (attractorIdeal_le_fixedIdeal (innerAction φ) l)) (leviHom (innerAction φ) l)) :=
  (exists_twistedCoordinates φ l).nonempty

end MainEquivalence
