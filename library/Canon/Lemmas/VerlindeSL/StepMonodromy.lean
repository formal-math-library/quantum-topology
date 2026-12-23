/-
The double braiding with the vector object on the steps of the alcove Pieri system.
-/
import Canon.Lemmas.KazhdanWenzl.PowerMonodromy
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.VerlindeSL.AlcoveLabelShift
import Canon.Lemmas.VerlindeSL.MonodromyLabels

/-!
# The double braiding on a step of alcove diagrams, and the Müger centre

Let `q ^ 2` have order `l > n ≥ 2`, let the Verlinde category `Ver q n` be braided so that the
braiding of the vector object `X` with itself is `γ` times the image of the generator of the
Hecke algebra on two strands, `t - (1 + t) e`, and let `P` be an alcove Pieri system of `X`
whose summands are cut out by the classes of the idempotents of the paths.

* `VerlindeSL.Ver.doubleBraiding_comp_projR`: on the summand `ν` of `T μ ⊗ X` the double
  braiding is the scalar `γ ^ (2 m) (q ^ 2) ^ (m + c)`, `m` the number of cells of `μ` and `c`
  the content of the new cell.
* `VerlindeSL.Ver.hasTrivialMugerCenter`: if `γ q = x` is a primitive `2 n l`-th root of unity
  and `q = x ^ (-n)`, the Müger centre is trivial.
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl

namespace VerlindeSL

/-- The class of the antisymmetrizer as an endomorphism of the tensor square of the vector
object of the Verlinde category. -/
noncomputable def Ver.squareAntisym (q : ℂˣ) (n : ℕ) :
    Ver.vectorObj q n ⊗ Ver.vectorObj q n ⟶ Ver.vectorObj q n ⊗ Ver.vectorObj q n :=
  Ver.squareEnd q n (OqSL.vectorAntisym q n)

section Linear

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- The value `t - (1 + t) e` of a generator of the Hecke algebra on a tensor power, with `e` on
two neighbouring factors. -/
private noncomputable def generatorValue {X : C} (e : X ⊗ X ⟶ X ⊗ X) (t : ℂ) (m i : ℕ) :
    lpow X m ⟶ lpow X m :=
  t • 𝟙 (lpow X m) - (1 + t) • ePlace e m i

private theorem lastTwo_eq_smul [MonoidalPreadditive C] [MonoidalLinear ℂ C] {X : C}
    {e b : X ⊗ X ⟶ X ⊗ X} {γ t : ℂ}
    (hb : b = γ • (t • 𝟙 (X ⊗ X) - (1 + t) • e)) {j : ℕ} {f : lpow X (j + 2) ⟶ lpow X (j + 2)}
    (hf : f = generatorValue e t (j + 2) j) : lastTwo b (lpow X j) = γ • f := by
  rw [hf, hb, generatorValue, ePlace_last]
  exact lastTwo_combination _ _ _ _ _

/-- The double braiding on the summand `N` of `T ⊗ X`, for a summand `T` of `L`, when the double
braiding of `L` is `c J` and `J` is the scalar `σ` on the idempotent of `N`. -/
private theorem doubleBraiding_comp_of_idem [BraidedCategory C] {X L T N : C} {p : L ⟶ T}
    {i : T ⟶ L} (hip : i ≫ p = 𝟙 T) {r : T ⊗ X ⟶ N} {J E : L ⊗ X ⟶ L ⊗ X} {c σ : ℂ}
    (hM : (β_ L X).hom ≫ (β_ X L).hom = c • J) (hJ : J ≫ E = σ • E) {s : N ⟶ L ⊗ X}
    (hE : (p ▷ X ≫ r) ≫ s = E) (hs : s ≫ p ▷ X ≫ r = 𝟙 N) :
    (β_ T X).hom ≫ (β_ X T).hom ≫ r = (c * σ) • r := by
  have hEr : E ≫ p ▷ X ≫ r = p ▷ X ≫ r := by rw [← hE, Category.assoc, hs, Category.comp_id]
  have hJr : J ≫ p ▷ X ≫ r = σ • (p ▷ X ≫ r) := by
    rw [← hEr, ← Category.assoc, hJ, Linear.smul_comp]
  have hi : i ▷ X ≫ p ▷ X = 𝟙 (T ⊗ X) := by rw [← comp_whiskerRight, hip, id_whiskerRight]
  have key : p ▷ X ≫ (β_ T X).hom ≫ (β_ X T).hom ≫ r = (c * σ) • (p ▷ X ≫ r) := by
    rw [BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc, ← Category.assoc (β_ L X).hom, hM,
      Linear.smul_comp, hJr, smul_smul]
  have key' := congrArg (fun z => i ▷ X ≫ z) key
  simpa only [Linear.comp_smul, reassoc_of% hi, Category.id_comp] using key'

end Linear

variable {q : ℂˣ} {n l : ℕ} [BraidedCategory (Ver q n).1]
  {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}

omit [BraidedCategory (Ver q n).1] in
private theorem wordEnd_heckeEnd_T_eq (ht : 1 + (q : ℂ) ^ 2 ≠ 0) (j : ℕ) :
    Ver.wordEnd q n (j + 2) (OqSL.heckeEnd q n (j + 2)
        (HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (n := j + 2) ⟨j, Nat.lt_succ_self j⟩)) =
      generatorValue (Ver.squareEnd q n (OqSL.vectorAntisym q n)) ((q : ℂ) ^ 2) (j + 2) j :=
  Ver.wordEnd_heckeEnd_T q n ht (j + 2) _

/-- **The double braiding on a step**: on the summand of the diagram `ν` in `T μ ⊗ X` it is the
scalar `γ ^ (2 m) (q ^ 2) ^ (m + c)`. -/
theorem Ver.doubleBraiding_comp_projR (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (γ : ℂ) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
      γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
        (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n))
    {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)} (h : Alc.edge n l m μ ν) :
    (β_ (P.T m μ) (Ver.vectorObj q n)).hom ≫ (β_ (Ver.vectorObj q n) (P.T m μ)).hom ≫
        P.projR μ ν =
      (γ ^ (2 * m) * ((q : ℂ) ^ 2) ^ ((m : ℤ) + addedContent n μ ν)) • P.projR μ ν := by
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have ht : 1 + (q : ℂ) ^ 2 ≠ 0 := one_add_sq_ne_zero_of_orderOf hl (by omega)
  let φ : ∀ j, HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) j →ₐ[ℂ]
      End (lpow (Ver.vectorObj q n) j) :=
    fun j => (Ver.wordEnd q n j).comp (OqSL.heckeEnd q n j)
  have hlast : ∀ j, lastTwo (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom
      (lpow (Ver.vectorObj q n) j) =
      γ • φ (j + 2) (HeckeAlgebraB.T _ _ (n := j + 2) ⟨j, Nat.lt_succ_self j⟩) :=
    fun j => lastTwo_eq_smul hβ (wordEnd_heckeEnd_T_eq ht j)
  obtain ⟨s⟩ := Alc.nonempty_pieriPath (n := n) (l := l) hn hnl m μ
  have hM := doubleBraiding_lpow φ (fun j x => Ver.wordEnd_heckeEnd_incl q n j x) γ hlast m
  have h1 := congrArg (Ver.wordEnd q n (m + 1)) (heckeEnd_jmMul_comp_alcoveIdem hl hnl m μ ν h s)
  rw [map_smul] at h1
  exact doubleBraiding_comp_of_idem (P.incl_proj_self _) hM
    ((map_mul (Ver.wordEnd q n (m + 1)) _ _).symm.trans h1) (hidem (m + 1) ν ⟨⟨μ, h⟩, s⟩)
    (P.incl_proj_self _)

/-- A diagram with fewer than `n` rows whose object has trivial double braiding with the vector
object is empty, when `γ q = x` is a primitive `2 n l`-th root of unity and `q = x ^ (-n)`. -/
theorem Ver.eq_zero_of_centralize (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (γ : ℂ) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
      γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
        (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n))
    {x : ℂ} (hx : IsPrimitiveRoot x (2 * n * l)) (hγ : γ * q = x) (hq : (q : ℂ) = (x ^ n)⁻¹)
    {m : ℕ} (μ : Alc n l m) (h0 : μ.1.1.rowLen (n - 1) = 0)
    (hc : TensorCat.Centralize (P.T m μ) (Ver.vectorObj q n)) : m = 0 := by
  refine Alc.eq_zero_of_forall_scalar_eq_one hx hq hn hnl μ h0 fun ν hν => ?_
  have h1 := Ver.doubleBraiding_comp_projR hn hl hnl hidem γ hβ hν
  rw [← Category.assoc, hc, Category.id_comp] at h1
  have hne : P.projR μ ν ≠ 0 := fun h => P.ne_zero (m + 1) ν (by
    rw [← P.inclR_projR μ ν hν, h, Limits.comp_zero])
  have h2 : γ ^ (2 * m) * ((q : ℂ) ^ 2) ^ ((m : ℤ) + addedContent n μ ν) = 1 := by
    by_contra hne1
    refine hne ?_
    have h3 : (γ ^ (2 * m) * ((q : ℂ) ^ 2) ^ ((m : ℤ) + addedContent n μ ν) - 1) •
        P.projR μ ν = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne1)
  rw [← h2, ← hγ, mul_pow, zpow_add₀ (pow_ne_zero 2 q.ne_zero), zpow_natCast, zpow_mul,
    zpow_ofNat, pow_mul (q : ℂ) 2 m]
  ring

/-- **The Müger centre of the Verlinde category is trivial** when the braiding of the vector
object with itself is `γ (t - (1 + t) e)` with `γ q = x` a primitive `2 n l`-th root of unity
and `q = x ^ (-n)`. -/
theorem Ver.hasTrivialMugerCenter (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (γ : ℂ) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
      γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
        (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n))
    {x : ℂ} (hx : IsPrimitiveRoot x (2 * n * l)) (hγ : γ * q = x)
    (hq : (q : ℂ) = (x ^ n)⁻¹) : TensorCat.HasTrivialMugerCenter (Ver q n).1 := by
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have : TensorCat.IsSemisimple (Ver q n).1 := Ver.isSemisimple
  have : Simple (𝟙_ (Ver q n).1) := Ver.simple_unit
  obtain ⟨P, hP, hidem, -⟩ := Ver.exists_alcovePieri_idem q n hn hl hnl
  rw [TensorCat.hasTrivialMugerCenter_iff_forall_simple ℂ]
  intro S hS hT
  obtain ⟨μ, h₁, h₂, ⟨e⟩⟩ := Ver.exists_reduced_of_simple hn hl hnl hP hidem S hS
  have hc := ((TensorCat.mugerCenter_iff (Ver q n).1).1 hT (Ver.vectorObj q n)).of_iso_left e
  have h0 : μ.rowLen (n - 1) = 0 := by
    by_contra h
    have h1 : (n - 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
    rw [YoungDiagram.mem_iff_lt_colLen] at h1
    omega
  have hm := Ver.eq_zero_of_centralize hn hl hnl hidem γ hβ hx hγ hq
    (Alc.ofReduced μ h₁ h₂) h0 hc
  have hroot : ∀ (j : ℕ) (κ : Alc n l j), j = 0 →
      Nonempty (P.T j κ ≅ 𝟙_ (Ver q n).1) := by
    rintro _ κ rfl
    exact ⟨eqToIso (congrArg (P.T 0) (P.root_unique κ)) ≪≫ P.unitIso⟩
  obtain ⟨u⟩ := hroot _ (Alc.ofReduced μ h₁ h₂) hm
  exact ⟨e ≪≫ u⟩

end VerlindeSL
