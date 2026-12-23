import Canon.Lemmas.MainEquivalence.Deformations.CoefficientPowers
import Canon.Lemmas.MainEquivalence.SingularSupport.ClassEigenvalues
import Canon.Lemmas.MainEquivalence.SingularSupport.CommutingCharacters
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Eigenvalues of maps with coefficients

Let the graded maps between two semifree modules be the maps of an object `X` of a braided category
to a sequence of objects, and let the classes of degree two act through maps `X ⟶ X ⊗ L`.  At a
rational point of the support these maps have eigenvalues.  The eigenvalues of a nilpotent matrix
are nilpotent, and a class whose eigenvalue is zero vanishes at the point.

## Main definitions and results

* `SatakeTheory.MainEquivalence.coefficientAction`: the action of the maps `X ⟶ X ⊗ L`.
* `SatakeTheory.MainEquivalence.exists_eigenvalues_of_functionals`: the eigenvalues.
-/

universe u

open CategoryTheory MonoidalCategory CommDGAlgCat DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.DGModule DirectSum TensorProduct

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The matrix of a nilpotent operator on a sum of copies of a module acts nilpotently. -/
theorem isNilpotent_homTensorHomMap_sum {k D D' E : Type*} [Field k] [AddCommGroup D] [Module k D]
    [AddCommGroup D'] [Module k D'] [AddCommGroup E] [Module k E] (K : E →ₗ[k] Module.End k D)
    {m : ℕ} {i : Fin m → D' →ₗ[k] D} {p : Fin m → D →ₗ[k] D'} (h : ∑ a, p a ∘ₗ i a = .id)
    {G : Module.End k D'} (hG : IsNilpotent G) {e : Fin m → Fin m → E}
    (he : ∀ a b, K (e a b) = i a ∘ₗ G ∘ₗ p b) :
    IsNilpotent (TensorProduct.homTensorHomMap (.id k) (Fin m → k) D (Fin m → k) D (K.lTensor _
      (∑ a, ∑ b, Matrix.toLin' (Matrix.single a b (1 : k)) ⊗ₜ[k] e a b))) := by
  let θ : (Fin m → k) ⊗[k] D →ₗ[k] D' :=
    TensorProduct.lift (∑ b, (LinearMap.proj b : (Fin m → k) →ₗ[k] k).smulRight (p b))
  let ι : D' →ₗ[k] (Fin m → k) ⊗[k] D :=
    ∑ a, TensorProduct.mk k (Fin m → k) D (Pi.single a 1) ∘ₗ i a
  obtain ⟨r, hr⟩ := hG
  set F := TensorProduct.homTensorHomMap (.id k) (Fin m → k) D (Fin m → k) D (K.lTensor _
    (∑ a, ∑ b, Matrix.toLin' (Matrix.single a b (1 : k)) ⊗ₜ[k] e a b)) with hF
  have h₁ : F = ι ∘ₗ G ∘ₗ θ := TensorProduct.ext' fun v d => by
    simp [hF, θ, ι, he, Matrix.single_mulVec_eq, TensorProduct.smul_tmul']
  have h₂ : θ ∘ₗ ι = .id := by
    rw [← h]
    ext g
    simp [θ, ι]
  have h₃ : F ∘ₗ ι = ι ∘ₗ G := by
    rw [h₁, LinearMap.comp_assoc, LinearMap.comp_assoc, h₂, LinearMap.comp_id]
  refine ⟨r + 1, ?_⟩
  calc F ^ (r + 1) = ((F ^ r) ∘ₗ ι) ∘ₗ G ∘ₗ θ := by rw [pow_succ, Module.End.mul_eq_comp, h₁]; rfl
    _ = 0 := by
      rw [Module.End.commute_pow_left_of_commute h₃, hr, LinearMap.comp_zero, LinearMap.zero_comp]

/-- **Eigenvalues on a part of a module.** Commuting operators on a submodule that generate the
functions have eigenvalues at a rational point of the support of the module, if a function that does
not vanish there takes the module to the submodule.  The eigenvalues of the matrix of a nilpotent
operator form a nilpotent matrix. -/
theorem exists_functional_of_injective {k S T D E : Type*} [Field k] [IsAlgClosed k] [CommRing S]
    [IsNoetherianRing S] [AddCommGroup T] [Module S T] [Module.Finite S T] [AddCommGroup D]
    [Module k D] [AddCommGroup E] [Module k E] {Ψ : D →+ T} (hΨ : Function.Injective Ψ)
    {f : k →+* S} (hf : ∀ c d, Ψ (c • d) = f c • Ψ d) (K : E →ₗ[k] Module.End k D)
    (hK : ∀ a b, Commute (K a) (K b))
    (hS : ∀ s : S, ∃ b ∈ Algebra.adjoin k (Set.range K), ∀ d, s • Ψ d = Ψ (b d))
    {P : PrimeSpectrum S} (hP : P ∈ Module.support S T) {t : S} (ht : t ∉ P.asIdeal)
    (h : ∀ z, ∃ n : ℕ, t ^ n • z ∈ Set.range Ψ) (hk : ∀ s, ∃ c, s - f c ∈ P.asIdeal) :
    ∃ A : Module.Dual k E,
      (∀ (s : S) (κ : E), (∀ x, s • Ψ x = Ψ (K κ x)) → s - f (A κ) ∈ P.asIdeal) ∧
      ∀ {D' : Type*} [AddCommGroup D'] [Module k D'] {m : ℕ} {i : Fin m → D' →ₗ[k] D}
        {p : Fin m → D →ₗ[k] D'} (_ : ∑ a, p a ∘ₗ i a = .id) {G : Module.End k D'}
        (_ : IsNilpotent G) {e : Fin m → Fin m → E} (_ : ∀ a b, K (e a b) = i a ∘ₗ G ∘ₗ p b),
        IsNilpotent (Matrix.of fun a b => A (e a b)) := by
  choose b hb hbΨ using hS
  let : Algebra k S := f.toAlgebra
  let : SMul S D := ⟨fun s => b s⟩
  let : Module S D := hΨ.module S Ψ fun s d => (hbΨ s d).symm
  let Ψ' : D →ₗ[S] T := { Ψ with map_smul' := fun s d => (hbΨ s d).symm }
  have : IsScalarTower k S D := IsScalarTower.of_algebraMap_smul fun c d =>
    hΨ ((hbΨ _ d).symm.trans (hf c d).symm)
  have : Module.Finite S D := Module.Finite.of_injective Ψ' hΨ
  have hP' : P ∈ Module.support S D := by
    obtain ⟨z, hz⟩ := Module.mem_support_iff'.1 hP
    obtain ⟨n, d, hd⟩ := h z
    refine Module.mem_support_iff'.2 ⟨d, fun r hr h₀ => hz (r * t ^ n) (fun hn => ?_) ?_⟩
    · exact (P.isPrime.mem_or_mem hn).elim hr fun hn => ht (P.isPrime.mem_of_pow_mem n hn)
    · rw [mul_smul, ← hd]
      exact (Ψ'.map_smul r d).symm.trans ((congrArg Ψ' h₀).trans Ψ'.map_zero)
  obtain ⟨A, hA, hA'⟩ := exists_functional_of_mem_support K hK (S := S) (P := P) hb hP' fun x => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := hk s
    exact ⟨c, (Ideal.Quotient.eq.2 hc).symm⟩
  refine ⟨A, fun s κ h => Ideal.Quotient.eq.1
    (hA s κ fun x => hΨ ((hbΨ s x).symm.trans (h x))).symm, fun h G hG e he => ?_⟩
  rw [← Matrix.isNilpotent_toLin'_iff]
  convert hA' _ (isNilpotent_homTensorHomMap_sum K h hG he)
  conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.of fun a b => A (e a b))]
  simp [← map_smul, Matrix.smul_single]

/-- Groups that are the members of a graded group in the degrees below one form a part of it. -/
theorem exists_injective_directSum {H : ℤ → Type*} [∀ n, AddCommGroup (H n)] {D : ℕ → Type*}
    [∀ n, AddCommGroup (D n)] (Φ : ∀ n : ℕ, H (-n) ≃+ D n) :
    ∃ Ψ : (⨁ n, D n) →+ ⨁ n, H n, Function.Injective Ψ ∧
      ∀ n d, Ψ (.of D n d) = .of H (-n) ((Φ n).symm d) := by
  let Ψ : (⨁ n, D n) →+ ⨁ n, H n := DirectSum.toAddMonoid fun n =>
    (DirectSum.of H (-n : ℤ)).comp (Φ n).symm.toAddMonoidHom
  have hΨ (n d) : Ψ (.of D n d) = .of H (-n) ((Φ n).symm d) := DirectSum.toAddMonoid_of _ n d
  have h (x : ⨁ n, D n) (n : ℕ) : Φ n (Ψ x (-n : ℤ)) = x n := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; exact map_zero (Φ n)
    | add x y hx hy => rw [map_add]; exact (map_add (Φ n) _ _).trans (congrArg₂ (· + ·) hx hy)
    | of m d =>
      rw [hΨ]
      obtain rfl | h := eq_or_ne m n
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same, AddEquiv.apply_symm_apply]
      · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ h.symm, map_zero]
  exact ⟨Ψ, fun x y hxy => DFinsupp.ext fun n => (h x n).symm.trans (hxy ▸ h y n), hΨ⟩

section Action

variable {k C : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {L : C} {J : ℕ → C} (a : ∀ n, J n ⊗ L ≅ J (n + 2))

variable (k) in
/-- **The action of maps with coefficients**: a map `Y ⟶ Y ⊗ L` acts on the maps from `Y` to a
sequence of objects that tensor products with `L` shift. -/
def coefficientAction (Y : C) : (Y ⟶ Y ⊗ L) →ₗ[k] Module.End k (⨁ n, (Y ⟶ J n)) :=
  (toModule k ℕ _ fun n => LinearMap.mk₂ k
    (fun (f : Y ⟶ J n) (φ : Y ⟶ Y ⊗ L) =>
      lof k ℕ (fun n => Y ⟶ J n) (n + 2) (φ ≫ f ▷ L ≫ (a n).hom))
    (fun f g φ => by simp) (fun c f φ => by simp) (fun f φ ψ => by simp)
    (fun c f φ => by simp)).flip

@[simp]
theorem coefficientAction_lof {Y : C} (φ : Y ⟶ Y ⊗ L) (n : ℕ) (f : Y ⟶ J n) :
    coefficientAction k a Y φ (lof k ℕ (fun n => Y ⟶ J n) n f) =
      lof k ℕ (fun n => Y ⟶ J n) (n + 2) (φ ≫ f ▷ L ≫ (a n).hom) := by
  simp [coefficientAction]

theorem coefficientAction_comp {Y Z : C} (i : Y ⟶ Z) (φ : Z ⟶ Z ⊗ L) (p : Z ⟶ Y) :
    coefficientAction k a Y (i ≫ φ ≫ p ▷ L) =
      lmap (fun n => Linear.leftComp k (J n) i) ∘ₗ coefficientAction k a Z φ ∘ₗ
        lmap (fun n => Linear.leftComp k (J n) p) := by
  ext n f : 2
  simp

theorem commute_coefficientAction {Y : C} {φ ψ : Y ⟶ Y ⊗ L} (h : φ ≫ ψ ▷ L = ψ ≫ φ ▷ L) :
    Commute (coefficientAction k a Y φ) (coefficientAction k a Y ψ) := by
  refine DirectSum.linearMap_ext _ fun n => LinearMap.ext fun f => ?_
  simp [reassoc_of% h]

/-- Nilpotent maps with coefficients act nilpotently. -/
theorem coefficientAction_pow_eq_zero {Y : C} {φ : Y ⟶ Y ⊗ L} {r : ℕ} (h : coefficientPow φ r = 0) :
    coefficientAction k a Y φ ^ r = 0 := by
  have key (r n : ℕ) (f : Y ⟶ J n) : ∃ (m : ℕ) (c : twisted L Y r ⟶ J m),
      (coefficientAction k a Y φ ^ r) (lof k ℕ (fun n => Y ⟶ J n) n f) =
        lof k ℕ (fun n => Y ⟶ J n) m (coefficientPow φ r ≫ c) := by
    induction r with
    | zero => exact ⟨n, f, congrArg (lof k ℕ (fun n => Y ⟶ J n) n) (Category.id_comp f).symm⟩
    | succ r ih =>
      obtain ⟨m, c, h⟩ := ih
      refine ⟨m + 2, c ▷ L ≫ (a m).hom, ?_⟩
      rw [pow_succ', Module.End.mul_apply, h, coefficientAction_lof, comp_whiskerRight,
        Category.assoc]
      exact congrArg _ (Category.assoc φ (coefficientPow φ r ▷ L) _).symm
  refine DirectSum.linearMap_ext _ fun n => LinearMap.ext fun f => ?_
  obtain ⟨m, c, h'⟩ := key r n f
  exact h'.trans (by rw [h, Limits.zero_comp, map_zero]; rfl)

end Action

section Classes

variable {k : Type u} [Field k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  {M N : SemifreeModule R.obj} {C : Type*} [Category* C] [Preadditive C] [Linear k C] {X : C}
  {J : ℕ → C}
  {Φ : ∀ n : ℕ, homHomology M.toDGModule N.toDGModule (-n) ≃+ (X ⟶ J n)}
  {Ψ : (⨁ n, (X ⟶ J n)) →+ TotalHom M N}
  (hΨ : ∀ n f, Ψ (.of (fun n => X ⟶ J n) n f) =
    .of (fun m => homHomology M.toDGModule N.toDGModule m) (-n) ((Φ n).symm f))

include hΨ

theorem map_smul_of_directSum
    (hΦ : ∀ (n : ℕ) (c : k) z, Φ n (algebraMap k (zeroHomology R) c • z) = c • Φ n z) (c : k)
    (x : ⨁ n, (X ⟶ J n)) :
    Ψ (c • x) = algebraMap (zeroHomology R) (SingularityRing R) (algebraMap k _ c) • Ψ x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | of n f =>
    rw [hΨ, algebraMap_smul_of, ← DirectSum.of_smul, hΨ]
    congr 1
    rw [AddEquiv.symm_apply_eq, hΦ, AddEquiv.apply_symm_apply]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {L : C}
  {a : ∀ n, J n ⊗ L ≅ J (n + 2)} {ξ : DegreeTwoClass R} {φ : X ⟶ X ⊗ L}
  (h : ∀ (n : ℕ) (h : -2 + -n = -((n + 2 : ℕ) : ℤ)) z,
    Φ (n + 2) (homComp h z (contractAtiyah M ξ)) = φ ≫ Φ n z ▷ L ≫ (a n).hom)

include h

theorem ι_smul_map (x : ⨁ n, (X ⟶ J n)) :
    SymmetricAlgebra.ι (zeroHomology R) (DegreeTwoClass R) ξ • Ψ x =
      Ψ (coefficientAction k a X φ x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | of n f =>
    have hn : -2 + -n = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hΨ, ι_smul_of, of_homComp_congr _ hn]
    refine Eq.trans ?_ ((congrArg Ψ (coefficientAction_lof a φ n f)).trans (hΨ _ _)).symm
    congr 1
    rw [AddEquiv.eq_symm_apply, h, AddEquiv.apply_symm_apply]

/-- A power of a class of degree two takes each graded map to the degrees below one. -/
theorem exists_ι_pow_smul_mem_range (z : TotalHom M N) :
    ∃ n : ℕ, SymmetricAlgebra.ι (zeroHomology R) (DegreeTwoClass R) ξ ^ n • z ∈ Set.range Ψ := by
  have hs (z) (n m : ℕ) (hz : SymmetricAlgebra.ι (zeroHomology R) (DegreeTwoClass R) ξ ^ n • z ∈
      Set.range Ψ) : SymmetricAlgebra.ι (zeroHomology R) (DegreeTwoClass R) ξ ^ (m + n) • z ∈
        Set.range Ψ := by
    induction m with
    | zero => rwa [zero_add]
    | succ m ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨_, (ι_smul_map hΨ h x).symm.trans (by rw [hx, smul_smul, ← pow_succ', add_right_comm])⟩
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by rw [smul_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    obtain ⟨x', hx'⟩ := hs x n m hn
    obtain ⟨y', hy'⟩ := hs y m n hm
    exact ⟨m + n, x' + y', by rw [map_add, hx', hy', smul_add, add_comm n m]⟩
  | of n y =>
    have key (r : ℕ) : ∃ m : ℤ, m = n - 2 * r ∧ ∃ y',
        SymmetricAlgebra.ι (zeroHomology R) (DegreeTwoClass R) ξ ^ r •
          DirectSum.of (fun m => homHomology M.toDGModule N.toDGModule m) n y = .of _ m y' := by
      induction r with
      | zero => exact ⟨n, by simp, y, by rw [pow_zero, one_smul]⟩
      | succ r ih =>
        obtain ⟨m, hm, y', hy'⟩ := ih
        exact ⟨m - 2, by push_cast; omega, _, by rw [pow_succ', mul_smul, hy', ι_smul_of]⟩
    obtain ⟨m, hm, y', hy'⟩ := key n.toNat
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = -l := ⟨(-m).toNat, by omega⟩
    exact ⟨_, .of _ l (Φ l y'), by rw [hΨ, AddEquiv.symm_apply_apply, hy']⟩

end Classes

/-- **Eigenvalues of maps with coefficients.** If the classes of degree two act on the maps between
two modules through maps `X ⟶ X ⊗ L`, these have eigenvalues at the rational points of the support.
The eigenvalues of the matrix of a nilpotent map form a nilpotent matrix, and a class with
eigenvalue zero vanishes at the point. -/
theorem exists_eigenvalues_of_functionals {k : Type u} [Field k] [IsAlgClosed k]
    {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)] [IsNoetherianRing (SingularityRing R)]
    {M N : SemifreeModule R.obj} [Module.Finite (SingularityRing R) (TotalHom M N)]
    {P : PrimeSpectrum (SingularityRing R)}
    (hP : P ∈ Module.support (SingularityRing R) (TotalHom M N))
    (hk : ∀ s, ∃ c : k, s - algebraMap (zeroHomology R) (SingularityRing R) (algebraMap k _ c) ∈
      P.asIdeal)
    (hN : ∀ r : zeroHomology R, ∃ c : k, ∀ (n : ℤ) (z : homHomology M.toDGModule N.toDGModule n),
      r • z = algebraMap k (zeroHomology R) c • z)
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {X L : C}
    (hL : (β_ L L).hom = 𝟙 _) {J : ℕ → C} (a : ∀ n, J n ⊗ L ≅ J (n + 2))
    (Φ : ∀ n : ℕ, homHomology M.toDGModule N.toDGModule (-n) ≃+ (X ⟶ J n))
    (hΦ : ∀ (n : ℕ) (c : k) z, Φ n (algebraMap k (zeroHomology R) c • z) = c • Φ n z)
    {E : Type*} [AddCommGroup E] [Module k E] (B : E →ₗ[k] (X ⟶ X ⊗ L))
    (hB : ∀ κ κ', B κ ≫ B κ' ▷ L = B κ' ≫ B κ ▷ L ≫ (α_ _ _ _).hom ≫ _ ◁ (β_ L L).hom ≫
      (α_ _ _ _).inv)
    (hc : ∀ ξ : DegreeTwoClass R, ∃ κ, ∀ (n : ℕ) (h : -2 + -n = -((n + 2 : ℕ) : ℤ)) z,
      Φ (n + 2) (homComp h z (contractAtiyah M ξ)) = B κ ≫ Φ n z ▷ L ≫ (a n).hom) :
    ∃ A : Module.Dual k E, (∀ κ, B κ = 0 → A κ = 0) ∧
      (∀ {Z} {m : ℕ} {i : Fin m → (X ⟶ Z)} {p : Fin m → (Z ⟶ X)} (_ : ∑ a, p a ≫ i a = 𝟙 Z)
        {φ : Z ⟶ Z ⊗ L} {n : ℕ} (_ : coefficientPow φ n = 0) {e : Fin m → Fin m → E}
        (_ : ∀ a b, i a ≫ φ ≫ p b ▷ L = B (e a b)), IsNilpotent (Matrix.of fun a b => A (e a b))) ∧
      ∀ (ξ : DegreeTwoClass R) κ, (∀ (n : ℕ) (h : -2 + -n = -((n + 2 : ℕ) : ℤ)) z,
        Φ (n + 2) (homComp h z (contractAtiyah M ξ)) = B κ ≫ Φ n z ▷ L ≫ (a n).hom) →
          A κ = 0 → SymmetricAlgebra.ι _ _ ξ ∈ P.asIdeal := by
  by_cases hι : ∀ ξ, SymmetricAlgebra.ι (zeroHomology R) (DegreeTwoClass R) ξ ∈ P.asIdeal
  · exact ⟨0, fun _ _ => rfl, fun _ _ _ _ _ _ => ⟨1, by rw [pow_one]; rfl⟩, fun ξ _ _ _ => hι ξ⟩
  push Not at hι
  obtain ⟨ξ₀, hξ₀⟩ := hι
  obtain ⟨κ₀, hκ₀⟩ := hc ξ₀
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := exists_injective_directSum
    (H := fun n => homHomology M.toDGModule N.toDGModule n) Φ
  have hS (s : SingularityRing R) : ∃ b ∈ Algebra.adjoin k
      (Set.range (coefficientAction k a X ∘ₗ B)), ∀ x, s • Ψ x = Ψ (b x) := by
    induction s using SymmetricAlgebra.induction with
    | algebraMap r =>
      obtain ⟨c, hc⟩ := hN r
      refine ⟨algebraMap k _ c, Subalgebra.algebraMap_mem _ c, fun x => ?_⟩
      rw [Module.algebraMap_end_apply, map_smul_of_directSum hΨΦ hΦ]
      generalize Ψ x = z
      induction z using DirectSum.induction_on with
      | zero => simp only [smul_zero]
      | add x y hx hy => simp only [smul_add, hx, hy]
      | of n z => rw [algebraMap_smul_of, algebraMap_smul_of, hc]
    | ι ξ =>
      obtain ⟨κ, hκ⟩ := hc ξ
      exact ⟨_, Algebra.subset_adjoin ⟨κ, rfl⟩, ι_smul_map hΨΦ hκ⟩
    | mul s t hs ht =>
      obtain ⟨b, hb, hb'⟩ := hs
      obtain ⟨c, hc, hc'⟩ := ht
      exact ⟨b * c, mul_mem hb hc, fun x => by rw [mul_smul, hc', hb']; rfl⟩
    | add s t hs ht =>
      obtain ⟨b, hb, hb'⟩ := hs
      obtain ⟨c, hc, hc'⟩ := ht
      exact ⟨b + c, add_mem hb hc, fun x => by rw [add_smul, hb', hc', ← map_add]; rfl⟩
  obtain ⟨A, hA, hA'⟩ := exists_functional_of_injective hΨ
    (f := (algebraMap (zeroHomology R) (SingularityRing R)).comp (algebraMap k _))
    (map_smul_of_directSum hΨΦ hΦ) (coefficientAction k a X ∘ₗ B)
    (fun κ κ' => commute_coefficientAction a ((hB κ κ').trans (by simp [hL]))) hS hP hξ₀
    (exists_ι_pow_smul_mem_range hΨΦ hκ₀) hk
  refine ⟨A, fun κ hκ => ?_, fun {Z m i p} h φ n hφ e he => ?_, fun ξ κ h hκ => ?_⟩
  · by_contra h
    have h' := hA 0 κ fun x => by simp [hκ]
    rw [zero_sub, neg_mem_iff] at h'
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h' ((isUnit_iff_ne_zero.2 h).map _))
  · refine hA' (D' := ⨁ n, (Z ⟶ J n)) (i := fun b => lmap fun n => Linear.leftComp k (J n) (i b))
      (p := fun b => lmap fun n => Linear.leftComp k (J n) (p b)) ?_
      ⟨n, coefficientAction_pow_eq_zero a hφ⟩ fun b c => ?_
    · ext l f : 2
      simp [← Category.assoc, ← map_sum, ← Preadditive.sum_comp, h]
    · rw [← coefficientAction_comp, he]
      rfl
  · have := hA _ κ (ι_smul_map hΨΦ h)
    rwa [hκ, map_zero, sub_zero] at this

end SatakeTheory.MainEquivalence
