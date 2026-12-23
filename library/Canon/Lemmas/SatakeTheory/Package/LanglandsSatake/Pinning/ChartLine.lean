import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.LanglandsSatake.Pinning.ConcentratedQuotient
import Canon.Lemmas.LanglandsSatake.Pinning.TwistedCyclic
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.ChernClass.TwoCharts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TransitionClass

/-!
# Extensions by a module with a coordinate socle

On an affine open with coordinates let a module over the differential operators be torsion along
`q` of the coordinates, with socle the functions on their zero locus, the other derivatives acting
as the derivations. Its extensions by the functions are in degree `q` alone when functions on the
locus have antiderivatives. Those by the extension of the functions through the logarithm of a
unit coordinate are at most a line in degree `q` when the logarithmic equation has only the
constants as solutions on the locus.

## Main results

* `LanglandsSatake.subsingleton_ext_sections_of_socle`: the vanishing off degree `q`.
* `LanglandsSatake.exists_smul_eq_of_socle`: the line.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Abelian Opposite DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands LanglandsStatement Semipurity SatakePackage.Semipurity
  CochainComplex

open scoped ModuleCat

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra operatorsRing sectionOperatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section

variable {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The frame of the coordinates in the operators on the open. -/
abbrev chartDifferentialFrame :
    DifferentialFrame Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U)) n :=
  differentialFrameOn X hU c

/-- The frame multiplies by functions. -/
theorem chartFrame_coeff (a : Γ(X.left, U)) :
    (chartDifferentialFrame hU c).coeff a = functionOperators X U a :=
  coe_differentialFrameOn_coeff X hU c a

/-- The functions with their generator are the trivial connection. -/
theorem structureModule_trivialConnection :
    (Function.Bijective fun r : Γ(X.left, U) => (chartDifferentialFrame hU c).coeff r •
        (show (sectionsAt U).obj (structureModule X) from (1 : Γ(X.left, U)))) ∧
      ∀ j, (chartDifferentialFrame hU c).op j •
        (show (sectionsAt U).obj (structureModule X) from (1 : Γ(X.left, U))) = 0 := by
  refine ⟨?_, coordinateOperator_one X hU c⟩
  have h : ∀ r : Γ(X.left, U), (chartDifferentialFrame hU c).coeff r •
      (show (structureModule X).val.obj (op U) from (1 : Γ(X.left, U))) = r := fun r => by
    rw [chartFrame_coeff]
    exact (functionOperators_smul_self X r 1).trans (mul_one r)
  exact ⟨fun r r' hrr => (h r).symm.trans (hrr.trans (h r')), fun r => ⟨_, h r⟩⟩

variable {q : ℕ} (e : Fin q ↪ Fin n)
  {L : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))}
  (hnil : ∀ j (ℓ : L), ∃ a : ℕ, functionOperators X U (c.coord (e j)) ^ a • ℓ = 0)
  {ε : L} (hann : ∀ a, functionOperators X U a • ε = 0 ↔
    a ∈ Ideal.span (Set.range fun j => c.coord (e j)))
  (hker : ∀ ℓ : L, (∀ j, functionOperators X U (c.coord (e j)) • ℓ = 0) →
    ∃ a, ℓ = functionOperators X U a • ε)
  (hop : ∀ i, i ∉ Set.range e → ∀ a, (chartDifferentialFrame hU c).op i •
    functionOperators X U a • ε = functionOperators X U (c.deriv i a) • ε)

/-- An element of the operators, acting linearly over the constants. -/
def operatorEnd (L : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))
    (P : (differentialOperatorSheaf X).obj.obj (op U)) : Module.End k L where
  toFun ℓ := P • ℓ
  map_add' := smul_add P
  map_smul' r ℓ := by
    change P • constantOperator X (op U) r • ℓ = constantOperator X (op U) r • P • ℓ
    rw [smul_smul, smul_smul, constantOperator_comm]

include hnil hann hker in
/-- The derivatives along the chosen coordinates act regularly, with quotient the socle, by a
projection commuting with the operators that commute with them and with the coordinates. -/
theorem exists_socleProjection (hq : q ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ j, σ (Fin.castLE hq j) = e j) :
    ∃ (K : Submodule k L) (b : L →ₗ[k] K) (d : Fin q → Module.End k L),
      (∀ j (ℓ : L), d j ℓ = (chartDifferentialFrame hU c).op (σ (Fin.castLE hq j)) • ℓ) ∧
      IsRegularFamily d b ∧
      (∀ z : K, ∃ a, (z : L) = functionOperators X U a • ε) ∧
      (∀ a, (b (functionOperators X U a • ε) : L) = functionOperators X U a • ε) ∧
      ∀ P, (∀ j, Commute P (functionOperators X U (c.coord (e j)))) →
        (∀ j, Commute P ((chartDifferentialFrame hU c).op (e j))) →
        ∀ ℓ, (b (P • ℓ) : L) = P • (b ℓ : L) := by
  classical
  let ψ := functionOperators X U
  let Φ : DifferentialFrame Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U)) n :=
    chartDifferentialFrame hU c
  let x : Fin q → Module.End k L := fun j => operatorEnd L (ψ (c.coord (e j)))
  let d : Fin q → Module.End k L := fun j => operatorEnd L (Φ.op (e j))
  have hrel : ∀ i a (ℓ : L), Φ.op i • ψ a • ℓ = ψ a • Φ.op i • ℓ + ψ (c.deriv i a) • ℓ :=
    fun i a ℓ => by
      rw [smul_smul, smul_smul, ← add_smul]
      exact congrArg (· • ℓ) (coordinateOperator_mul X hU c i a)
  have hpow : ∀ j (a : ℕ) (ℓ : L), (x j ^ a) ℓ = ψ (c.coord (e j)) ^ a • ℓ := fun j a => by
    induction a with
    | zero => simp
    | succ a ih =>
      intro ℓ
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, mul_smul]
      rfl
  obtain ⟨b, hb, hreg⟩ := WeylTorsion.exists_isRegularFamily (x := x) (d := d)
    (fun j => LinearMap.ext fun ℓ => by
      change Φ.op (e j) • ψ (c.coord (e j)) • ℓ - ψ (c.coord (e j)) • Φ.op (e j) • ℓ = ℓ
      rw [hrel, CoordinateSystem.deriv_coord, if_pos rfl, map_one, one_smul, add_sub_cancel_left])
    (fun i j hij => LinearMap.ext fun ℓ => by
      change ψ (c.coord (e i)) • Φ.op (e j) • ℓ = Φ.op (e j) • ψ (c.coord (e i)) • ℓ
      rw [hrel, CoordinateSystem.deriv_coord, if_neg (e.injective.ne hij.symm), map_zero,
        zero_smul, add_zero])
    (fun i j => LinearMap.ext fun ℓ => by
      change ψ (c.coord (e i)) • ψ (c.coord (e j)) • ℓ = ψ (c.coord (e j)) • ψ (c.coord (e i)) • ℓ
      rw [smul_smul, smul_smul, ← map_mul, ← map_mul, mul_comm])
    (fun i j => LinearMap.ext fun ℓ => by
      change Φ.op (e i) • Φ.op (e j) • ℓ = Φ.op (e j) • Φ.op (e i) • ℓ
      rw [smul_smul, smul_smul, (Φ.op_commute _ _).eq])
    (fun j ℓ => (hnil j ℓ).imp fun a ha => (hpow j a ℓ).trans ha)
  refine ⟨_, b, d, fun j ℓ => by rw [hσ]; rfl, hreg,
    fun z => hker z fun j => (Submodule.mem_iInf _).1 z.2 j, fun a => ?_, fun P hPx hPd ℓ => ?_⟩
  · have hmem : ψ a • ε ∈ ⨅ j, LinearMap.ker (x j) := (Submodule.mem_iInf _).2 fun j => by
      change ψ (c.coord (e j)) • ψ a • ε = 0
      rw [smul_smul, ← map_mul, mul_comm, map_mul, mul_smul,
        (hann _).2 (Ideal.subset_span ⟨j, rfl⟩), smul_zero]
    exact congrArg Subtype.val (hb ⟨_, hmem⟩)
  · have hmem : P • (b ℓ : L) ∈ ⨅ j, LinearMap.ker (x j) := (Submodule.mem_iInf _).2 fun j => by
      change ψ (c.coord (e j)) • P • (b ℓ : L) = 0
      rw [smul_smul, ← (hPx j).eq, mul_smul,
        show ψ (c.coord (e j)) • (b ℓ : L) = 0 from (Submodule.mem_iInf _).1 (b ℓ).2 j, smul_zero]
    have hstable : (⨆ j, LinearMap.range (d j)) ≤
        (⨆ j, LinearMap.range (d j)).comap (operatorEnd L P) := iSup_le fun j => by
      rintro _ ⟨m, rfl⟩
      refine Submodule.mem_iSup_of_mem j ⟨P • m, ?_⟩
      change Φ.op (e j) • P • m = P • Φ.op (e j) • m
      rw [smul_smul, smul_smul, (hPd j).eq]
    have hdiff : P • (ℓ - (b ℓ : L)) ∈ ⨆ j, LinearMap.range (d j) :=
      hstable (hreg.2.1 ▸ LinearMap.mem_ker.2 (by rw [map_sub, hb, sub_self]))
    rw [← hreg.2.1, LinearMap.mem_ker, smul_sub, map_sub, sub_eq_zero] at hdiff
    rw [hdiff]
    exact congrArg Subtype.val (hb ⟨_, hmem⟩)

include hnil hann hker hop in
/-- **The vanishing off degree `q`.** -/
theorem subsingleton_ext_sections_of_socle
    [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
    (hanti : ∀ l, l ∉ Set.range e → ∀ a, ∃ m,
      c.deriv l m - a ∈ Ideal.span (Set.range fun j => c.coord (e j)) ∧
      ∀ l', l' ∉ Set.range e → l' ≠ l →
        c.deriv l' a ∈ Ideal.span (Set.range fun j => c.coord (e j)) →
          c.deriv l' m ∈ Ideal.span (Set.range fun j => c.coord (e j)))
    {i : ℕ} (hi : i ≠ q) :
    Subsingleton (Ext.{u} ((sectionsAt U).obj (structureModule X)) L i) := by
  classical
  obtain ⟨hq, σ, hσ, hσ'⟩ := exists_perm_castLE e
  let Φ : DifferentialFrame Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U)) n :=
    chartDifferentialFrame hU c
  obtain ⟨hgen, hone⟩ := structureModule_trivialConnection hU c
  obtain ⟨K, b, d, hd, ⟨hsurj, hbker, hbreg⟩, hK, hbψ, hbP⟩ :=
    exists_socleProjection hU c e hnil hann hker hq σ hσ
  have hcomm : ∀ l, l ∉ Set.range e → ∀ ℓ, (b (Φ.op l • ℓ) : L) = Φ.op l • (b ℓ : L) :=
    fun l hl => hbP _ (fun j => by
      rw [← chartFrame_coeff hU c]
      exact commute_op_coeff Φ ((c.deriv_coord _ _).trans (if_neg fun h => hl ⟨j, h.symm⟩)))
      fun j => Φ.op_commute _ _
  refine subsingleton_ext_cyclicQuotient (fun p => Φ.op (σ p))
    (fun p p' => Φ.op_commute _ _) _ (isRegularFamily_rightMul Φ hgen hone σ) hq L b d hd hsurj
    hbker hbreg (fun l hl ℓ hℓ => ?_) hi
  obtain ⟨a, ha⟩ := hK (b ℓ)
  obtain ⟨m, hm, hm'⟩ := hanti (σ l) (hσ' l hl) a
  refine ⟨functionOperators X U m • ε, fun l' hl' hlt => Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [hcomm _ (hσ' l' hl'), hbψ, hop _ (hσ' l' hl'), (hann _).2, Submodule.coe_zero]
    refine hm' _ (hσ' l' hl') (σ.injective.ne hlt.ne) ((hann _).1 ?_)
    rw [← hop _ (hσ' l' hl'), ← ha, ← hcomm _ (hσ' l' hl'), hℓ l' hl' hlt, Submodule.coe_zero]
  · rw [hcomm _ (hσ' l hl), hbψ, hop _ (hσ' l hl), ha, ← sub_eq_zero, ← sub_smul, ← map_sub]
    exact (hann _).2 hm

end

variable (W : X.left.affineOpens) {n : ℕ} (c : CoordinateSystem k Γ(X.left, W.1) (Fin n)) {q : ℕ}
  (e : Fin q ↪ Fin n) {L : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W.1))}
  (hnil : ∀ j (ℓ : L), ∃ a : ℕ, functionOperators X W.1 (c.coord (e j)) ^ a • ℓ = 0)
  {ε : L} (hann : ∀ a, functionOperators X W.1 a • ε = 0 ↔
    a ∈ Ideal.span (Set.range fun j => c.coord (e j)))
  (hker : ∀ ℓ : L, (∀ j, functionOperators X W.1 (c.coord (e j)) • ℓ = 0) →
    ∃ a, ℓ = functionOperators X W.1 a • ε)
  (hop : ∀ i, i ∉ Set.range e → ∀ a, (chartDifferentialFrame W.2 c).op i •
    functionOperators X W.1 a • ε = functionOperators X W.1 (c.deriv i a) • ε)

omit hnil hann hker hop in
/-- A coordinate derivative on the functions of the open. -/
theorem operatorAt_op_apply (j : Fin n) (a : Γ(X.left, W.1)) :
    (operatorAt (X := X) ((chartDifferentialFrame W.2 c).op j) W le_rfl).1 a = c.deriv j a :=
  congrArg (fun P : differentialOperators k Γ(X.left, W.1) => P.1 a)
    ((AlgEquiv.ofBijective _ (evalOperators_bijective X W.2 c)).apply_symm_apply
      (c.derivOperator j))

omit hnil hann hker hop in
/-- A coordinate derivative kills the constants on every open inside. -/
theorem op_mem_augmentationSections (j : Fin n) :
    (chartDifferentialFrame W.2 c).op j ∈ augmentationSections X W.1 := fun V => by
  have h := congrArg (restrictSections X V.2)
    ((operatorAt_op_apply W c j 1).trans (c.deriv j).map_one_eq_zero)
  refine Eq.trans ?_ (h.trans (map_zero _))
  exact (congrArg (((chartDifferentialFrame W.2 c).op j).1 V)
      (map_one (restrictSections X V.2)).symm).trans
    (((chartDifferentialFrame W.2 c).op j).2.1 ⟨W.1, le_rfl⟩ V V.2 1).symm

include hnil hann hker hop in
/-- **The line.** An extension of the functions by themselves through the logarithm of a unit
coordinate has at most a line of extensions by the module in degree `q`. -/
theorem exists_smul_eq_of_socle
    [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W.1)))]
    {l : Fin n} (hl : l ∉ Set.range e) (g : Γ(X.left, W.1)ˣ) (hg : c.coord l = g)
    (hsolve : ∀ a, (∀ j, j ∉ Set.range e → j ≠ l →
        c.deriv j a ∈ Ideal.span (Set.range fun j => c.coord (e j))) →
      c.deriv l (g * c.deriv l a) ∈ Ideal.span (Set.range fun j => c.coord (e j)) →
      ∃ r : k, a - algebraMap k Γ(X.left, W.1) r ∈ Ideal.span (Set.range fun j => c.coord (e j)))
    (E : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W.1)))
    (f : (sectionsAt W.1).obj (structureModule X) ⟶ E)
    (r : E ⟶ (sectionsAt W.1).obj (structureModule X)) (e₂ : E)
    (hE : IsTransitionExtension W g E f r e₂) (z z' : Ext.{u} E L q) (hz : z ≠ 0) :
    ∃ a : k, z' = a • z := by
  classical
  obtain ⟨hq, σ, hσ, hσ'⟩ := exists_perm_castLE e
  let ψ := functionOperators X W.1
  let Φ : DifferentialFrame Γ(X.left, W.1) ((differentialOperatorSheaf X).obj.obj (op W.1)) n :=
    chartDifferentialFrame W.2 c
  obtain ⟨hgen, hone⟩ := structureModule_trivialConnection W.2 c
  obtain ⟨hf, hexact, hre, hact⟩ := hE
  obtain ⟨K, b, d, hd, ⟨hsurj, hbker, hbreg⟩, hK, hbψ, hbP⟩ :=
    exists_socleProjection W.2 c e hnil hann hker hq σ hσ
  let S : ShortComplex (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W.1))) :=
    ShortComplex.mk f r (ModuleCat.hom_ext (LinearMap.ext fun s => hexact.apply_apply_eq_zero s))
  have hrsurj : Function.Surjective r.hom := fun s => by
    obtain ⟨a, rfl⟩ := hgen.2 s
    exact ⟨Φ.coeff a • e₂, (map_smul r.hom _ _).trans (congrArg _ hre)⟩
  have hS : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun m hm => (hexact m).1 hm
      mono_f := (ModuleCat.mono_iff_injective _).2 hf
      epi_g := (ModuleCat.epi_iff_surjective _).2 hrsurj }
  have hdg : ∀ j, c.deriv j (g : Γ(X.left, W.1)) = if j = l then 1 else 0 := fun j => by
    rw [← hg]
    exact c.deriv_coord j l
  have hlog : ∀ j, Φ.op j • e₂ =
      f.hom (show Γ(X.left, W.1) from (↑g⁻¹ : Γ(X.left, W.1)) * c.deriv j g) := fun j => by
    refine (hact _ (op_mem_augmentationSections W c j)).trans (congrArg f.hom ?_)
    refine (logDerivative_of_leibniz g _ fun a a' => ?_).trans
      (congrArg ((↑g⁻¹ : Γ(X.left, W.1)) * ·) (operatorAt_op_apply W c j g))
    rw [operatorAt_op_apply, operatorAt_op_apply, operatorAt_op_apply, Derivation.leibniz]
    rfl
  have hv : ∀ j, j ≠ l → Φ.der j (g : Γ(X.left, W.1)) = 0 := fun j hj =>
    (hdg j).trans (if_neg hj)
  have hel : Φ.op l • e₂ = Φ.coeff (↑(1 : Γ(X.left, W.1)ˣ) * ↑g⁻¹) •
      S.f (show (sectionsAt W.1).obj (structureModule X) from (1 : Γ(X.left, W.1))) := by
    rw [hlog, hdg, if_pos rfl, mul_one, Units.val_one, one_mul, ← map_smul,
      show Φ.coeff (↑g⁻¹ : Γ(X.left, W.1)) = ψ (↑g⁻¹ : Γ(X.left, W.1)) from
        chartFrame_coeff W.2 c _]
    exact congrArg f.hom
      ((functionOperators_smul_self X (↑g⁻¹ : Γ(X.left, W.1)) 1).trans
        (mul_one (↑g⁻¹ : Γ(X.left, W.1)))).symm
  let δ : Fin n → Module.End k K := fun j => b ∘ₗ operatorEnd L (Φ.op j) ∘ₗ K.subtype
  let μ : Module.End k K := b ∘ₗ operatorEnd L (Φ.coeff g) ∘ₗ K.subtype
  have hfix : ∀ z : K, b (z : L) = z := fun z => Subtype.ext (by
    obtain ⟨a, ha⟩ := hK z
    rw [ha, hbψ])
  have hmove : ∀ P, (∀ j, Commute P (ψ (c.coord (e j)))) →
      (∀ j, Commute P (Φ.op (e j))) → ∀ ℓ, b (P • ℓ) = b (P • (b ℓ : L)) := fun P hx hd' ℓ => by
    rw [← hbP P hx hd' ℓ, hfix]
  have hle : q ≤ σ.symm l := by
    by_contra h
    exact hl ⟨⟨_, not_le.1 h⟩, (hσ _).symm.trans (σ.apply_symm_apply l)⟩
  obtain ⟨τ, hτ, hτr⟩ := exists_injective_ext_twisted (k := k) Φ g hv hS hgen hone hgen hone 1
    (fun j => (Φ.der j).map_one_eq_zero) hre
    (fun j hj => by rw [hlog, hdg, if_neg hj, mul_zero]; exact map_zero f.hom)
    hel σ hq hle L b d hd hsurj hbker hbreg δ μ
    (fun j hj ℓ => hmove _ (fun p => by
      rw [← chartFrame_coeff W.2 c]
      refine commute_op_coeff Φ ((c.deriv_coord _ _).trans (if_neg fun h => ?_))
      have := hσ' _ hj
      rw [σ.apply_symm_apply] at this
      exact this ⟨p, h.symm⟩) (fun p => Φ.op_commute _ _) ℓ)
    (fun ℓ => hmove _ (fun p => by
      rw [← chartFrame_coeff W.2 c]
      exact (Commute.all (g : Γ(X.left, W.1)) _).map Φ.coeff)
      (fun p => (commute_op_coeff Φ (hv _ fun h => hl ⟨p, h⟩)).symm) ℓ)
  have hline : ∀ γ, ∃ s : k, τ γ = s • b ε := fun γ => by
    obtain ⟨a, ha⟩ := hK (τ γ)
    have hδ : ∀ {j : Fin n} {w : K} {a : Γ(X.left, W.1)}, j ∉ Set.range e →
        (w : L) = ψ a • ε → (δ j w : L) = ψ (c.deriv j a) • ε := fun {j w a} hj hw => by
      change (b (Φ.op j • (w : L)) : L) = _
      rw [hw, hop j hj, hbψ]
    have hμ : ∀ {w : K} {a : Γ(X.left, W.1)},
        (w : L) = ψ a • ε → (μ w : L) = ψ (g * a) • ε := fun {w a} hw => by
      change (b (Φ.coeff g • (w : L)) : L) = _
      rw [hw, smul_smul, show Φ.coeff g = ψ g from chartFrame_coeff W.2 c _, ← map_mul]
      exact hbψ _
    obtain ⟨h1, h2⟩ := hτr γ
    obtain ⟨s, hs⟩ := hsolve a
      (fun j hj hjl => (hann _).1 (by
        rw [← hδ hj ha, h1 j hjl ?_, Submodule.coe_zero]
        by_contra h
        exact hj ⟨⟨_, not_le.1 h⟩, (hσ _).symm.trans (σ.apply_symm_apply j)⟩))
      ((hann _).1 (by rw [← hδ hl (hμ (hδ hl ha)), h2, Submodule.coe_zero]))
    refine ⟨s, Subtype.ext ?_⟩
    have h0 : (b ε : L) = ε := by
      simpa [ψ] using hbψ 1
    rw [Submodule.coe_smul, h0, ha, ← sub_eq_zero]
    change ψ a • ε - constantOperator X (op W.1) s • ε = 0
    rw [← functionOperators_algebraMap, ← sub_smul, ← map_sub]
    exact (hann _).2 hs
  obtain ⟨s, hs⟩ := hline z
  obtain ⟨s', hs'⟩ := hline z'
  have hs0 : s ≠ 0 := fun h => hz (hτ (by rw [hs, h, zero_smul, map_zero]))
  exact ⟨s' / s, hτ (by rw [map_smul, hs, hs', smul_smul, div_mul_cancel₀ _ hs0])⟩

end SatakePackage.LanglandsSatake

end
