import Canon.Soergel.Singular.SquareMaps

/-!
# The maps of a crossing square to zero and respect the degrees

Two successive maps between the bimodules of a crossing split off two roots, and everything
pulled back is symmetric in them, so the composite coefficient vanishes.

## Main results

* `Soergel.Singular.squareUp_squareUp`, `Soergel.Singular.squareDown_squareDown`.
* `Soergel.Singular.squareUp_mem`, `Soergel.Singular.squareDown_mem`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

/-- A ring map that fixes the scalars commutes with evaluation of polynomials. -/
theorem map_aeval_of_commutes {k T U σ : Type*} [CommRing k] [CommRing T] [CommRing U]
    [Algebra k T] [Algebra k U] (Φ : T →+* U)
    (hΦ : ∀ c, Φ (algebraMap k T c) = algebraMap k U c) (g : σ → T) (f : MvPolynomial σ k) :
    Φ (MvPolynomial.aeval g f) = MvPolynomial.aeval (fun i => Φ (g i)) f :=
  MvPolynomial.comp_aeval_apply g ({ Φ with commutes' := hΦ } : T →ₐ[k] U) f

/-- The map of root rings over an algebra map fixes the scalars. -/
theorem adjoinRootMap_algebraMap {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (φ : R →+* S) (hφ : ∀ c, φ (algebraMap k R c) = algebraMap k S c)
    (P : R[X]) (Q : S[X]) (h : Q ∣ P.map φ) (c : k) :
    AdjoinRoot.map φ P Q h (algebraMap k (AdjoinRoot P) c) = algebraMap k (AdjoinRoot Q) c := by
  rw [IsScalarTower.algebraMap_apply k R (AdjoinRoot P), AdjoinRoot.algebraMap_eq,
    AdjoinRoot.map_of, hφ, IsScalarTower.algebraMap_apply k S (AdjoinRoot Q),
    AdjoinRoot.algebraMap_eq]

/-- A polynomial pushed into a root ring, mapped along a map of root rings. -/
theorem map_map_algebraMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : R[X])
    (Q : S[X]) (h : Q ∣ P.map φ) (F : R[X]) :
    (F.map (algebraMap R (AdjoinRoot P))).map (AdjoinRoot.map φ P Q h) =
      (F.map φ).map (algebraMap S (AdjoinRoot Q)) := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext r
  simp [AdjoinRoot.algebraMap_eq]

variable (k : Type) [CommRing k] {a b i : ℕ}

/-- Two successive maps `squareUp` compose to zero. -/
theorem squareUp_squareUp (ha : i + 1 < a) (hb : i + 1 < b) (x : SquareRing k a b i) :
    squareUp k ha hb (squareUp k (i := i) (by omega) (by omega) x) = 0 := by
  rcases subsingleton_or_nontrivial (SquareRing k a b (i + 1 + 1)) with _ | _
  · exact Subsingleton.elim _ _
  have ha' : i < a := by omega
  have hb' : i < b := by omega
  set P := squarePoly k a b (i + 1 + 1) .common
  set P₁ := squarePoly k a b (i + 1) .common
  have hP : P.Monic := (hasTop_squarePoly k _).monic
  have hP₁ : P₁.Monic := (hasTop_squarePoly k _).monic
  set φ := (upHom k ha hb).toRingHom
  have hq : quotientPoly P = P₁.map φ := by
    rw [map_upHom k ha hb, monicOf_upGen_common]
    rfl
  set Φ := AdjoinRoot.map φ P₁ (quotientPoly P) (hq ▸ dvd_rfl)
  have h1 : squareUp k ha hb (squareUp k ha' hb' x) =
      twoRootCoeff hP i (Φ (upHom k ha' hb' x)) := by
    rw [twoRootCoeff, rootCoeff_map φ hP₁ (monic_quotientPoly hP) hq]
    rfl
  have hsym' : ∀ f : MvPolynomial (SquareGen a b i) k,
      Φ (MvPolynomial.aeval (upGen k) f) ∈ symmetricPart P := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, adjoinRootMap_algebraMap (k := k) φ (fun c => (upHom k ha hb).commutes c),
        IsScalarTower.algebraMap_apply k (SquareRing k a b (i + 1 + 1))]
      exact Subalgebra.algebraMap_mem _ _
    | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
    | mul_X f g hf =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X]
      refine mul_mem hf ?_
      rw [upGen, map_upImage, show Φ (AdjoinRoot.root P₁) = rootOne P from AdjoinRoot.map_root _ _ _ _]
      have hpoly : ∀ {n : ℕ} (g : Fin n → SquareGen a b (i + 1)), (upPoly k g).map Φ =
          (monicOf fun r => upGen k (g r)).map (algebraMap _ _) := fun g => by
        rw [upPoly, map_map_algebraMap, map_upHom k ha hb]
      rcases g with r | r | r | r | r <;> simp only [upImage] <;> refine coeff_mem_symmetricPart ?_ _
      · rw [hpoly, monicOf_upGen_common]
        exact twice_divByMonic_mem_symmetricLifts P
      · rw [hpoly, monicOf_upGen_leftFirst k ha]
        exact twice_mul_mem_symmetricLifts _
      · rw [hpoly, monicOf_upGen_leftSecond, upPoly, Polynomial.map_map,
          ← IsScalarTower.algebraMap_eq]
        exact map_algebraMap_mem_symmetricLifts _
      · rw [hpoly, monicOf_upGen_rightFirst k hb]
        exact twice_mul_mem_symmetricLifts _
      · rw [hpoly, monicOf_upGen_rightSecond, upPoly, Polynomial.map_map,
          ← IsScalarTower.algebraMap_eq]
        exact map_algebraMap_mem_symmetricLifts _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [h1, upHom_mk]
  simpa using twoRootCoeff_symmetric hP
    (show P.natDegree = i + 2 from (hasTop_squarePoly k _).natDegree_eq) 1 (hsym' f)

/-- Two successive maps `squareDown` compose to zero. -/
theorem squareDown_squareDown (ha : i + 1 < a) (hb : i + 1 < b)
    (x : SquareRing k a b (i + 1 + 1)) :
    squareDown k (i := i) (by omega) (by omega) (squareDown k ha hb x) = 0 := by
  rcases subsingleton_or_nontrivial (SquareRing k a b i) with _ | _
  · exact Subsingleton.elim _ _
  have ha' : i < a := by omega
  have hb' : i < b := by omega
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  set π := Ideal.Quotient.mk (squareIdeal k a b (i + 1))
  set P' := squarePoly k a b (i + 1) .leftFirst
  set P₀ := freePoly k a b (i + 1) .leftFirst
  set P := squarePoly k a b i .leftFirst
  have hP₀ : P₀.Monic := (hasTop_monicOf _).monic
  have hP' : P'.Monic := (hasTop_squarePoly k _).monic
  have hP : P.Monic := (hasTop_squarePoly k _).monic
  let F : ∀ {n : ℕ}, (Fin n → SquareGen a b (i + 1)) → (AdjoinRoot P₀)[X] :=
    fun g => (freePoly k a b (i + 1) g).map (algebraMap _ _)
  let g₀ : SquareGen a b (i + 1 + 1) → AdjoinRoot P₀ := downImage a b (i + 1) (F .common)
    (F .leftFirst) (F .leftSecond) (F .rightFirst) (F .rightSecond) (AdjoinRoot.root _)
  let w := (F (SquareGen.rightSecond : Fin a → _)).eval (AdjoinRoot.root P₀) *
    MvPolynomial.aeval g₀ f
  have hπ : P' = P₀.map π := (map_mk_freePoly k _).symm
  have h1 : squareDown k ha hb (Ideal.Quotient.mk _ f) =
      π (rootCoeff hP₀ (a - (i + 1) - 1) w) := by
    rw [← rootCoeff_map π hP₀ hP' hπ, squareDown_mk]
    congr 1
    set Φ := AdjoinRoot.map π P₀ P' (hπ ▸ dvd_rfl)
    have hF : ∀ {n : ℕ} (g : Fin n → SquareGen a b (i + 1)),
        (F g).map Φ = downPoly k g := fun g => by
      rw [map_map_algebraMap, map_mk_freePoly]
      rfl
    have hk : ∀ c, Φ (algebraMap k (AdjoinRoot P₀) c) = algebraMap k (AdjoinRoot P') c :=
      adjoinRootMap_algebraMap (k := k) π (fun _ => rfl) _ _ _
    rw [map_mul, map_aeval_of_commutes Φ hk]
    congr 1
    · rw [downClass, ← eval_map_apply, hF, AdjoinRoot.map_root]
    · congr 2
      funext g
      rw [map_downImage, hF, hF, hF, hF, hF, AdjoinRoot.map_root]
      rfl
  set G := (MvPolynomial.aeval (R := k) (downGen k (a := a) (b := b) (i := i))).toRingHom
  have hG : quotientPoly P = P₀.map G := by
    rw [map_freePoly, monicOf_downGen_leftFirst k ha']
    rfl
  set Ψ := AdjoinRoot.map G P₀ (quotientPoly P) (hG ▸ dvd_rfl)
  have hΨ : ∀ {n : ℕ} (g : Fin n → SquareGen a b (i + 1)),
      (F g).map Ψ = (monicOf fun r => downGen k (g r)).map (algebraMap _ _) := fun g => by
    rw [map_map_algebraMap, map_freePoly]
  have hsym : ∀ f : MvPolynomial (SquareGen a b (i + 1 + 1)) k, Ψ (MvPolynomial.aeval g₀ f) ∈ symmetricPart P := by
    intro f
    have hk : ∀ c, Ψ (algebraMap k (AdjoinRoot P₀) c) =
        algebraMap k (AdjoinRoot (quotientPoly P)) c :=
      adjoinRootMap_algebraMap (k := k) G (fun c => MvPolynomial.aeval_C _ c) _ _ _
    rw [map_aeval_of_commutes Ψ hk]
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k (SquareRing k a b i)]
      exact Subalgebra.algebraMap_mem _ _
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | mul_X f g hf =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine mul_mem hf ?_
      rw [map_downImage, show Ψ (AdjoinRoot.root P₀) = rootOne P from AdjoinRoot.map_root _ _ _ _]
      rcases g with r | r | r | r | r <;> simp only [downImage] <;> refine coeff_mem_symmetricPart ?_ _
      · rw [hΨ, monicOf_downGen_common]
        exact twice_mul_mem_symmetricLifts _
      · rw [hΨ, monicOf_downGen_leftFirst k ha']
        exact twice_divByMonic_mem_symmetricLifts _
      · rw [hΨ, monicOf_downGen_leftSecond, downPoly, Polynomial.map_map,
          ← IsScalarTower.algebraMap_eq]
        exact map_algebraMap_mem_symmetricLifts _
      · rw [hΨ, monicOf_downGen_rightFirst k hb']
        exact twice_divByMonic_mem_symmetricLifts _
      · rw [hΨ, monicOf_downGen_rightSecond, downPoly, Polynomial.map_map,
          ← IsScalarTower.algebraMap_eq]
        exact map_algebraMap_mem_symmetricLifts _
  set D := squarePoly k a b i SquareGen.rightSecond
  have h2 : algebraMap _ _ (downClass k a b i) * Ψ w =
      aeval (rootOne P) D * aeval (rootTwo P) D * Ψ (MvPolynomial.aeval g₀ f) := by
    have hone : Ψ ((F (SquareGen.rightSecond : Fin a → _)).eval (AdjoinRoot.root P₀)) =
        aeval (rootOne P) D := by
      rw [← eval_map_apply, hΨ, monicOf_downGen_rightSecond, downPoly, Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq, AdjoinRoot.map_root, eval_map, aeval_def]
      rfl
    have htwo : algebraMap _ (AdjoinRoot (quotientPoly P)) (downClass k a b i) =
        aeval (rootTwo P) D := by
      rw [downClass, downPoly, eval_map, ← aeval_def, rootTwo, aeval_algebraMap_apply]
    rw [map_mul, hone, htwo]
    ring
  rw [h1, squareDown_mk]
  change rootCoeff hP (a - i - 1) (downClass k a b i * G (rootCoeff hP₀ _ w)) = 0
  rw [← rootCoeff_map G hP₀ (monic_quotientPoly hP) hG, ← rootCoeff_algebraMap_mul,
    show a - i - 1 = a - (i + 1) - 1 + 1 by omega, h2]
  refine twoRootCoeff_symmetric hP ?_ D (hsym f)
  rw [(hasTop_squarePoly k _).natDegree_eq]
  omega

section Degree

theorem isHomogeneousPoly_squarePoly_common :
    IsHomogeneousPoly (squarePiece k a b i) (2 * i) (squarePoly k a b i .common) :=
  isHomogeneousPoly_squarePoly k a b i fun _ => rfl

theorem isHomogeneousPoly_squarePoly_leftFirst : IsHomogeneousPoly (squarePiece k a b i)
    (2 * (a - i : ℕ)) (squarePoly k a b i .leftFirst) :=
  isHomogeneousPoly_squarePoly k a b i fun _ => rfl

/-- The map `squareUp` lowers the degree by `2 i`. -/
theorem squareUp_mem (ha : i < a) (hb : i < b) {d : ℤ} {x : SquareRing k a b i}
    (hx : x ∈ squarePiece k a b i d) :
    squareUp k ha hb x ∈ squarePiece k a b (i + 1) (d - 2 * i) := by
  rcases subsingleton_or_nontrivial (SquareRing k a b (i + 1)) with _ | _
  · rw [Subsingleton.elim (squareUp k ha hb x) 0]
    exact zero_mem _
  obtain ⟨f, hf, rfl⟩ := hx
  rw [squareUp_apply]
  refine rootCoeff_mem _ ?_ ?_
  · rw [(hasTop_squarePoly k _).natDegree_eq]
    exact isHomogeneousPoly_squarePoly_common k
  refine aeval_mem (fun g => ?_) ((MvPolynomial.mem_weightedHomogeneousSubmodule k _ _ _).mp hf)
  set 𝒜 := rootPiece (squarePiece k a b (i + 1)) (squarePoly k a b (i + 1) .common)
  have hz := root_mem_rootPiece (𝒜 := squarePiece k a b (i + 1))
    (squarePoly k a b (i + 1) .common)
  have hp : ∀ {n : ℕ} {g : Fin n → SquareGen a b (i + 1)},
      (∀ r : Fin n, squareWeight a b (i + 1) (g r) = 2 * ((n : ℤ) - r)) →
        IsHomogeneousPoly 𝒜 (2 * n) (upPoly k g) := fun hg =>
    (isHomogeneousPoly_squarePoly k a b _ hg).map fun _ _ => algebraMap_mem_rootPiece _
  rcases g with r | r | r | r | r
  · refine mem_of_eq ((hp (g := SquareGen.common) fun _ => rfl).divByMonic_X_sub_C hz r) ?_
    simp only [squareWeight]; push_cast; ring
  · refine mem_of_eq ((IsHomogeneousPoly.X_sub_C hz).mul
      (hp (g := SquareGen.leftFirst) fun _ => rfl) r) ?_
    simp only [squareWeight]; omega
  · refine mem_of_eq ((hp (g := SquareGen.leftSecond) fun _ => rfl) r) ?_
    simp only [squareWeight]; ring
  · refine mem_of_eq ((IsHomogeneousPoly.X_sub_C hz).mul
      (hp (g := SquareGen.rightFirst) fun _ => rfl) r) ?_
    simp only [squareWeight]; omega
  · refine mem_of_eq ((hp (g := SquareGen.rightSecond) fun _ => rfl) r) ?_
    simp only [squareWeight]; ring

/-- The map `squareDown` raises the degree by `2 (i + 1)`. -/
theorem squareDown_mem (ha : i < a) (hb : i < b) {d : ℤ} {x : SquareRing k a b (i + 1)}
    (hx : x ∈ squarePiece k a b (i + 1) d) :
    squareDown k ha hb x ∈ squarePiece k a b i (d + 2 * (i + 1)) := by
  rcases subsingleton_or_nontrivial (SquareRing k a b i) with _ | _
  · rw [Subsingleton.elim (squareDown k ha hb x) 0]
    exact zero_mem _
  obtain ⟨f, hf, rfl⟩ := hx
  rw [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, squareDown_mk]
  set 𝒜 := rootPiece (squarePiece k a b i) (squarePoly k a b i .leftFirst)
  have hz := root_mem_rootPiece (𝒜 := squarePiece k a b i) (squarePoly k a b i .leftFirst)
  have hp : ∀ {n : ℕ} {g : Fin n → SquareGen a b i},
      (∀ r : Fin n, squareWeight a b i (g r) = 2 * ((n : ℤ) - r)) →
        IsHomogeneousPoly 𝒜 (2 * n) (downPoly k g) := fun hg =>
    (isHomogeneousPoly_squarePoly k a b _ hg).map fun _ _ => algebraMap_mem_rootPiece _
  have hclass : downClass k a b i ∈ 𝒜 (2 * a) :=
    (hp (g := SquareGen.rightSecond) fun _ => rfl).eval_mem hz
  have hg : MvPolynomial.aeval (downGen k) f ∈ 𝒜 d := by
    refine aeval_mem (fun g => ?_)
      ((MvPolynomial.mem_weightedHomogeneousSubmodule k _ _ _).mp hf)
    rcases g with r | r | r | r | r
    · refine mem_of_eq ((IsHomogeneousPoly.X_sub_C hz).mul
        (hp (g := SquareGen.common) fun _ => rfl) r) ?_
      simp only [squareWeight]; push_cast; ring
    · refine mem_of_eq ((hp (g := SquareGen.leftFirst) fun _ => rfl).divByMonic_X_sub_C hz r) ?_
      simp only [squareWeight]; omega
    · refine mem_of_eq ((hp (g := SquareGen.leftSecond) fun _ => rfl) r) ?_
      simp only [squareWeight]; ring
    · refine mem_of_eq ((hp (g := SquareGen.rightFirst) fun _ => rfl).divByMonic_X_sub_C hz r) ?_
      simp only [squareWeight]; omega
    · refine mem_of_eq ((hp (g := SquareGen.rightSecond) fun _ => rfl) r) ?_
      simp only [squareWeight]; ring
  refine mem_of_eq (rootCoeff_mem _ ?_ (SetLike.GradedMul.mul_mem hclass hg)) (by omega)
  rw [(hasTop_squarePoly k _).natDegree_eq]
  exact isHomogeneousPoly_squarePoly_leftFirst k

end Degree

end Soergel.Singular
