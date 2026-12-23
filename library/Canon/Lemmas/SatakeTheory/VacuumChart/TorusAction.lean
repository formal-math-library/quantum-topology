import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyPrestack
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.SatakeTheory.VacuumChart.CentralAutomorphism
import Canon.Lemmas.SatakeTheory.VacuumChart.Scaling
import Canon.Lemmas.SatakeTheory.VacuumChart.TwistedFamily
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightFunctions

/-!
# The action of the torus on families twisted by exponentials

A family of torsors induced from a split torus is twisted by exponentials of derivations of weights,
with parameters as coefficients. A point of the torus acts on the maps out of the twisted family: it
scales the functions of weights and the parameters.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsScaled`: the action of a point of the torus.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isScaled`: the action exists.
* `SatakeTheory.CoarseFunctor.exists_scaling_twist`: the action of the multiplicative group.
-/

noncomputable section

open TensorProduct CategoryTheory RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode IsSelfPairing)
open ClassicalLanglands.BunG DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong chartFamilies ChartFamily algHom_ext_of_hom)

universe u

namespace SatakeTheory.CoarseFunctor

section Word

variable {k H B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] {P : AffineTorsor k H B}

/-- The exponential of a derivation preserves the subspaces that the derivation preserves. -/
theorem expHom_mem {η : nilpotentDerivations P} {Z : Submodule k P} (h : ∀ z ∈ Z, η.1 z ∈ Z)
    {z : P} (hz : z ∈ Z) : (expHom η).toAlgHom z ∈ Z := by
  obtain ⟨N, hN⟩ := η.2.2 z
  have hp (n : ℕ) : (η.1 ^ n) z ∈ Z := by
    induction n with
    | zero => exact hz
    | succ n ih => rw [pow_succ']; exact h _ ih
  show Module.End.locExp η.1 η.2.2 z ∈ Z
  rw [Module.End.locExp_apply_eq_truncExp η.2.2 hN le_rfl, Module.End.truncExp_apply]
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (hp n)

/-- A word of exponentials preserves the subspaces that the derivations preserve. -/
theorem expWord_mem {L : List (B × nilpotentDerivations P)} {Z : Submodule k P}
    (h : ∀ p ∈ L, ∀ z ∈ Z, algebraMap B P p.1 * p.2.1 z ∈ Z) {z : P} (hz : z ∈ Z) :
    (expWord L).toAlgHom z ∈ Z := by
  induction L with
  | nil => exact hz
  | cons p L ih =>
    exact expHom_mem (η := scale p.1 p.2) (h p List.mem_cons_self)
      (ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

end Word

section Chart

variable {k H Λ B B' S : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing S] [Algebra k S]
  {ψ : B →ₐ[k] B'} {φ φ' : B' →ₐ[k] S} {π : H →ₐc[k] AddMonoidAlgebra k Λ}
  {T : AffineTorsor k H B} {U : AffineTorsor k (AddMonoidAlgebra k Λ) B}
  {T' : AffineTorsor k H B'} {Y : AffineTorsor k H S}

/-- The maps out of a base change of an induced torsor may be scaled, with a new map of the
bases. -/
theorem exists_scaled_extension {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}
    {μ : H →ₗ[k] k} (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (r : HomAlong π (AlgHom.id k B) T U) (j : AffineTorsor.Hom ψ T T')
    (hφ : ∀ b, φ' (ψ b) = φ (ψ b)) (g : AffineTorsor.Hom φ T' Y) (ε : Multiplicative Λ →* S) :
    ∃ g' : AffineTorsor.Hom φ' T' Y, ∀ χ, ∀ x ∈ weightFunctions r χ,
      g'.toAlgHom (j.toAlgHom x) = algebraMap S Y (ε (.ofAdd χ)) * g.toAlgHom (j.toAlgHom x) := by
  obtain ⟨f', hf'⟩ := exists_scaled_hom r hσ hc hμ htop (g.comp j (χ := φ.comp ψ) fun _ ↦ rfl) ε
  obtain ⟨g', hg', -⟩ := j.existsUnique_extend (χ := φ') (χ' := φ.comp ψ) (fun b ↦ (hφ b).symm) f'
  exact ⟨g', fun χ x hx ↦ (DFunLike.congr_fun hg' x).trans (hf' χ x hx)⟩

/-- **Central points of the torus** act on functions of weights by the characters. -/
theorem centralAut_apply_of_mem_weightFunctions (r : HomAlong π (AlgHom.id k B) T U) {z : H →ₐ[k] B}
    (hz : ∀ a, z.toLinearMap.rTensor H (Coalgebra.comul (R := k) a) =
      z.toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a)))
    {t : AddMonoidAlgebra k Λ →ₐ[k] B} (ht : ∀ a, z a = t (π a)) {ω : Λ} {x : T}
    (hx : x ∈ weightFunctions r ω) :
    (T.centralAut hz).toAlgHom x = algebraMap B T (t (.single ω 1)) * x := by
  let f := T.centralAut hz
  have hf (x : T) : r.toAlgHom (f.toAlgHom x) = Algebra.TensorProduct.lift (AlgHom.id k U.A)
      ((IsScalarTower.toAlgHom k B U.A).comp t) (fun _ _ ↦ .all _ _)
        (U.coaction.coact (r.toAlgHom x)) := by
    refine (congrArg r.toAlgHom (T.isAlgebraCoaction.act_apply _ _ x)).trans ?_
    rw [r.coact_apply]
    generalize T.coaction.coact x = w
    induction w with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x h => simp [ht, r.map_algebraMap]
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, mul_add]
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul, hx, (T.centralAut hz).map_algebraMap, mul_left_comm]
    rfl
  | mem x hx =>
    obtain ⟨n, c, v, i, hc, hv, rfl⟩ := hx
    have h : f.mapRows v = t (.single ω 1) • v := (r.bijective_mapRows hc).1 <|
      Subtype.ext <| funext fun j ↦ by
        rw [map_smul]
        refine (hf _).trans ?_
        rw [show U.coaction.coact _ = _ from hv j, Algebra.TensorProduct.lift_tmul, mul_comm]
        exact (Algebra.smul_def _ _).symm
    exact (congrFun (congrArg Subtype.val h) i).trans (Algebra.smul_def _ _)

/-- Central points of the torus act on the images of functions of weights by the characters. -/
theorem centralAut_apply_map (r : HomAlong π (AlgHom.id k B) T U) (j : AffineTorsor.Hom ψ T T')
    (g : AffineTorsor.Hom φ T' Y) {t : AddMonoidAlgebra k Λ →ₐ[k] k}
    (ht : IsCentralPoint (t.comp (π : H →ₐ[k] AddMonoidAlgebra k Λ))) {z : H →ₐ[k] S}
    (hz : ∀ a, z.toLinearMap.rTensor H (Coalgebra.comul (R := k) a) =
      z.toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a)))
    (hzt : ∀ a, z a = algebraMap k S (t (π a))) {ω : Λ} {x : T} (hx : x ∈ weightFunctions r ω) :
    (Y.centralAut hz).toAlgHom (g.toAlgHom (j.toAlgHom x)) =
      algebraMap k Y (t (.single ω 1)) * g.toAlgHom (j.toAlgHom x) := by
  let f := g.comp j (χ := φ.comp ψ) fun _ ↦ rfl
  refine (f.apply_centralAut (TwoChartTorsor.central_comp ht (Algebra.ofId k B))
    (fun a ↦ ((φ.comp ψ).commutes _).trans (hzt a).symm) hz x).symm.trans ?_
  rw [centralAut_apply_of_mem_weightFunctions r _ (t := (Algebra.ofId k B).comp t) (fun _ ↦ rfl) hx,
    map_mul, f.map_algebraMap]
  refine (congrArg (algebraMap S Y · * _) ((φ.comp ψ).commutes _)).trans ?_
  rw [← IsScalarTower.algebraMap_apply k S Y]
  rfl

end Chart

section Family

variable {k H Λ B S S' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B] [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : TwoChartTorsor H C B}
  {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B} (r : FamilyAlong π T U) {m : ℕ} (χ : Fin m → Λ)
  {T' : TwoChartTorsor H C (MvPolynomial (Fin m) B)}
  (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin m) B)) T T')
  {θ : AffineTorsor.Hom (AlgHom.id k (MvPolynomial (Fin m) B ⊗[k] C.A)) T'.P T'.P}
  {φ φ' φ'' : MvPolynomial (Fin m) B →ₐ[k] S} {Y : TwoChartTorsor H C S}
  {Y' : TwoChartTorsor H C S'}

/-- The map `g'` out of a twisted family is the map `g` after the action of the point `ε` of the
torus. -/
structure IsScaled (ε : Multiplicative Λ →* Sˣ) (g : TwoChartTorsor.Hom φ (T'.twist θ) Y)
    (g' : TwoChartTorsor.Hom φ' (T'.twist θ) Y) : Prop where
  /-- The parameters of the family that is twisted do not move. -/
  apply_C : ∀ b, φ' (.C b) = φ (.C b)
  /-- The coefficients have weights. -/
  apply_X : ∀ i, φ' (.X i) = ε (.ofAdd (χ i)) * φ (.X i)
  map₀ : ∀ ω, ∀ x ∈ weightFunctions r.hom₀ ω,
    g'.map₀ (j.map₀ x) = paramHom Y.P₀ (ε (.ofAdd (-ω))) * g.map₀ (j.map₀ x)
  map₁ : ∀ ω, ∀ x ∈ weightFunctions r.hom₁ ω,
    g'.map₁ (j.map₁ x) = paramHom Y.P₁ (ε (.ofAdd (-ω))) * g.map₁ (j.map₁ x)
  map : ∀ ω, ∀ x ∈ weightFunctions r.hom ω,
    g'.map (j.map x) = paramHom Y.P (ε (.ofAdd (-ω))) * g.map (j.map x)

variable {r χ j} {ε ε' : Multiplicative Λ →* Sˣ} {g : TwoChartTorsor.Hom φ (T'.twist θ) Y}
  {g' : TwoChartTorsor.Hom φ' (T'.twist θ) Y} {g'' : TwoChartTorsor.Hom φ'' (T'.twist θ) Y}

/-- The unit of the torus does nothing. -/
theorem isScaled_one : IsScaled r χ j 1 g g :=
  ⟨fun _ ↦ rfl, by simp, by simp, by simp, by simp⟩

/-- The action of a product. -/
theorem IsScaled.trans (h : IsScaled r χ j ε g g') (h' : IsScaled r χ j ε' g' g'') :
    IsScaled r χ j (ε' * ε) g g'' := by
  refine ⟨fun b ↦ ?_, fun i ↦ ?_, fun ω x hx ↦ ?_, fun ω x hx ↦ ?_, fun ω x hx ↦ ?_⟩
  · rw [h'.apply_C, h.apply_C]
  · rw [h'.apply_X, h.apply_X, MonoidHom.mul_apply, Units.val_mul, mul_assoc]
  · rw [h'.map₀ ω x hx, h.map₀ ω x hx, MonoidHom.mul_apply, Units.val_mul, map_mul, mul_assoc]
  · rw [h'.map₁ ω x hx, h.map₁ ω x hx, MonoidHom.mul_apply, Units.val_mul, map_mul, mul_assoc]
  · rw [h'.map ω x hx, h.map ω x hx, MonoidHom.mul_apply, Units.val_mul, map_mul, mul_assoc]

/-- The action commutes with maps of the target. -/
theorem IsScaled.comp (h : IsScaled r χ j ε g g') {ρ : S →ₐ[k] S'}
    (f : TwoChartTorsor.Hom ρ Y Y') :
    IsScaled r χ j ((Units.map (ρ : S →* S')).comp ε) (f.comp g) (f.comp g') := by
  refine ⟨fun b ↦ ?_, fun i ↦ ?_, fun ω x hx ↦ ?_, fun ω x hx ↦ ?_, fun ω x hx ↦ ?_⟩
  · exact congrArg ρ (h.apply_C b)
  · exact (congrArg ρ (h.apply_X i)).trans (map_mul ρ _ _)
  · exact (congrArg f.map₀ (h.map₀ ω x hx)).trans ((map_mul f.map₀ _ _).trans
      (congrArg (· * _) (f.hom₀.apply_paramHom _)))
  · exact (congrArg f.map₁ (h.map₁ ω x hx)).trans ((map_mul f.map₁ _ _).trans
      (congrArg (· * _) (f.hom₁.apply_paramHom _)))
  · exact (congrArg f.map (h.map ω x hx)).trans ((map_mul f.map _ _).trans
      (congrArg (· * _) (f.homOverlap.apply_paramHom _)))

/-- The map after the action is determined. -/
theorem IsScaled.agrees (h : IsScaled r χ j ε g g') (h' : IsScaled r χ j ε g g'') :
    g'.Agrees g'' := by
  obtain rfl : φ' = φ'' := AlgHom.coe_ringHom_injective <| MvPolynomial.ringHom_ext
    (fun b ↦ (h.apply_C b).trans (h'.apply_C b).symm)
    fun i ↦ (h.apply_X i).trans (h'.apply_X i).symm
  refine ⟨rfl, algHom_ext_of_hom j.hom₀ (fun b ↦ ?_) ?_, algHom_ext_of_hom j.hom₁ (fun b ↦ ?_) ?_,
    algHom_ext_of_hom j.homOverlap (fun b ↦ ?_) ?_⟩
  · exact (g'.map_algebraMap₀ b).trans (g''.map_algebraMap₀ b).symm
  · exact algHom_ext_of_weightFunctions r.hom₀ fun ω x hx ↦
      (h.map₀ ω x hx).trans (h'.map₀ ω x hx).symm
  · exact (g'.map_algebraMap₁ b).trans (g''.map_algebraMap₁ b).symm
  · exact algHom_ext_of_weightFunctions r.hom₁ fun ω x hx ↦
      (h.map₁ ω x hx).trans (h'.map₁ ω x hx).symm
  · exact (g'.map_algebraMap b).trans (g''.map_algebraMap b).symm
  · exact algHom_ext_of_weightFunctions r.hom fun ω x hx ↦
      (h.map ω x hx).trans (h'.map ω x hx).symm

end Family

section Twist

variable {k H Λ B S : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [IsAddTorsionFree Λ] [CommRing B] [Algebra k B]
  [CommRing S] [Algebra k S] {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ}
  {T : TwoChartTorsor H C B} {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B}
  (r : FamilyAlong π T U) {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The nilpotent derivation of an adjoint row of weight not zero. -/
def weightDerivation {χ : Λ} (hχ : χ ≠ 0) {v : T.P.rows fun i j ↦ antipode k (d j i)}
    (hv : v ∈ weightRows r.hom _ χ) : nilpotentDerivations T.P :=
  ⟨_, adjointDerivation_mem_nilpotentDerivations r.hom hd hχ hv⟩

variable {m : ℕ} {χ : Fin m → Λ} (hχ : ∀ i, χ i ≠ 0)
  {v : Fin m → T.P.rows fun i j ↦ antipode k (d j i)} (hv : ∀ i, v i ∈ weightRows r.hom _ (χ i))
  {T' : TwoChartTorsor H C (MvPolynomial (Fin m) B)}
  (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin m) B)) T T')
  {η : Fin m → nilpotentDerivations T'.P}
  (hη : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r hd (hχ i) (hv i)).1 a))
  {φ φ' : MvPolynomial (Fin m) B →ₐ[k] S} {Y : TwoChartTorsor H C S}
  {ε : Multiplicative Λ →* Sˣ}

include hη in
/-- Scaling the parameters and the functions of weights commutes with the word of exponentials. -/
theorem apply_paramWord_of_scaled
    {g : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k C.A)) T'.P Y.P}
    {g' : AffineTorsor.Hom (Algebra.TensorProduct.map φ' (AlgHom.id k C.A)) T'.P Y.P}
    (hX : ∀ i, φ' (.X i) = ε (.ofAdd (χ i)) * φ (.X i))
    (hg : ∀ ω, ∀ x ∈ weightFunctions r.hom ω, g'.toAlgHom (j.map x) =
      paramHom Y.P (ε (.ofAdd (-ω))) * g.toAlgHom (j.map x)) {ω : Λ} {x : T.P}
    (hx : x ∈ weightFunctions r.hom ω) :
    g'.toAlgHom ((paramWord (List.ofFn fun i ↦ (.X i, η i))).toAlgHom (j.map x)) =
      paramHom Y.P (ε (.ofAdd (-ω))) *
        g.toAlgHom ((paramWord (List.ofFn fun i ↦ (.X i, η i))).toAlgHom (j.map x)) := by
  let Z : Submodule k T'.P := Submodule.span k {z | ∃ (p : MvPolynomial (Fin m) B) (τ : Λ),
    ∃ x ∈ weightFunctions r.hom (ω + τ), φ' p = ε (.ofAdd τ) * φ p ∧
      paramHom T'.P p * j.map x = z}
  have hZ (z : T'.P) (hz : z ∈ Z) :
      g'.toAlgHom z = paramHom Y.P (ε (.ofAdd (-ω))) * g.toAlgHom z := by
    induction hz using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, mul_add]
    | smul a x _ hx => rw [map_smul, map_smul, hx, mul_smul_comm]
    | mem z hz =>
      obtain ⟨p, τ, x, hx, hp, rfl⟩ := hz
      have h : ε (.ofAdd τ) * ε (.ofAdd (-(ω + τ))) = ε (.ofAdd (-ω)) := by
        rw [← map_mul, ← ofAdd_add]
        simp
      rw [map_mul, map_mul, g'.apply_paramHom, g.apply_paramHom, hg _ x hx, hp, ← h]
      simp only [Units.val_mul, map_mul]
      ring
  refine hZ _ (expWord_mem (fun p hp z hz ↦ ?_) (Submodule.subset_span ⟨1, 0, x, ?_, ?_, ?_⟩))
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    show paramHom T'.P (.X i) * (η i).1 z ∈ Z
    induction hz using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem z hz =>
      obtain ⟨p, τ, x, hx, hp, rfl⟩ := hz
      refine Submodule.subset_span ⟨.X i * p, χ i + τ, (weightDerivation r hd (hχ i) (hv i)).1 x,
        ?_, ?_, ?_⟩
      · have := adjointDerivation_mem_weightFunctions r.hom hd (hv i) hx
        rwa [add_assoc, add_comm τ] at this
      · rw [map_mul, map_mul, hX, hp, ofAdd_add, map_mul, Units.val_mul]
        ring
      · have h : (η i).1 (paramHom T'.P p) = 0 :=
          ((η i).2.1.apply_algebraMap _).trans (map_zero _)
        rw [(η i).2.1.leibniz, h, mul_zero, add_zero, hη, map_mul, mul_assoc]
        rfl
  · simpa using hx
  · simp
  · simp

include hη in
/-- **The torus acts on the maps out of a family twisted by exponentials.** -/
theorem exists_isScaled {N : ℕ} {c : Fin N → Fin N → H} {σ : Equiv.Perm (Fin N)}
    {μ : H →ₗ[k] k} (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)
    (g : TwoChartTorsor.Hom φ (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))) Y)
    (ε : Multiplicative Λ →* Sˣ) :
    ∃ (φ' : MvPolynomial (Fin m) B →ₐ[k] S) (g' : TwoChartTorsor.Hom φ'
      (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))) Y), IsScaled r χ j ε g g' := by
  let ι := IsScalarTower.toAlgHom k B (MvPolynomial (Fin m) B)
  obtain ⟨φ', hC, hX⟩ : ∃ φ' : MvPolynomial (Fin m) B →ₐ[k] S, (∀ b, φ' (.C b) = φ (.C b)) ∧
      ∀ i, φ' (.X i) = ε (.ofAdd (χ i)) * φ (.X i) :=
    ⟨{ MvPolynomial.eval₂Hom (φ.toRingHom.comp MvPolynomial.C)
          fun i ↦ (ε (.ofAdd (χ i)) : S) * φ (.X i) with
        commutes' := fun x ↦ (MvPolynomial.eval₂_C _ _ _).trans (φ.commutes x) },
      fun _ ↦ MvPolynomial.eval₂_C .., fun _ ↦ MvPolynomial.eval₂_X ..⟩
  have hφ {A : Type u} [CommRing A] [Algebra k A] (x : B ⊗[k] A) :
      Algebra.TensorProduct.map φ' (AlgHom.id k A) (Algebra.TensorProduct.map ι (AlgHom.id k A) x) =
        Algebra.TensorProduct.map φ (AlgHom.id k A)
          (Algebra.TensorProduct.map ι (AlgHom.id k A) x) := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a => exact congrArg (· ⊗ₜ[k] a) (hC x)
  let ε' (A : Type u) [CommRing A] [Algebra k A] : Multiplicative Λ →* S ⊗[k] A :=
    (algebraMap S (S ⊗[k] A) : S →* S ⊗[k] A).comp ((Units.coeHom S).comp ε⁻¹)
  have hε (ω : Λ) : ε (.ofAdd (-ω)) = (ε (.ofAdd ω))⁻¹ := by rw [ofAdd_neg, map_inv]
  obtain ⟨g₀, h₀⟩ := exists_scaled_extension hσ hc hμ htop r.hom₀ j.hom₀ hφ g.hom₀ (ε' C.A₀)
  obtain ⟨g₁, h₁⟩ := exists_scaled_extension hσ hc hμ htop r.hom₁ j.hom₁ hφ g.hom₁ (ε' C.A₁)
  obtain ⟨g', h'⟩ := exists_scaled_extension hσ hc hμ htop r.hom j.homOverlap hφ g.homOverlap
    (ε' C.A)
  replace h₀ (ω : Λ) (x) (hx : x ∈ weightFunctions r.hom₀ ω) : g₀.toAlgHom (j.map₀ x) =
      paramHom Y.P₀ (ε (.ofAdd (-ω))) * g.map₀ (j.map₀ x) := hε ω ▸ h₀ ω x hx
  replace h₁ (ω : Λ) (x) (hx : x ∈ weightFunctions r.hom₁ ω) : g₁.toAlgHom (j.map₁ x) =
      paramHom Y.P₁ (ε (.ofAdd (-ω))) * g.map₁ (j.map₁ x) := hε ω ▸ h₁ ω x hx
  replace h' (ω : Λ) (x) (hx : x ∈ weightFunctions r.hom ω) : g'.toAlgHom (j.map x) =
      paramHom Y.P (ε (.ofAdd (-ω))) * g.map (j.map x) := hε ω ▸ h' ω x hx
  refine ⟨φ', ⟨g₀.toAlgHom, g₁.toAlgHom, g'.toAlgHom, g₀.map_algebraMap, g₁.map_algebraMap,
    g'.map_algebraMap, g₀.isEquivariant, g₁.isEquivariant, g'.isEquivariant, ?_, ?_⟩,
    hC, hX, h₀, h₁, h'⟩
  · refine algHom_ext_of_hom j.hom₀ (fun b ↦ ?_)
      (algHom_ext_of_weightFunctions r.hom₀ fun ω x hx ↦ ?_)
    · refine (congrArg g'.toAlgHom (T'.ι₀.map_algebraMap b)).trans ((g'.map_algebraMap _).trans ?_)
      refine Eq.trans ?_ ((congrArg Y.ι₀.toAlgHom (g₀.map_algebraMap b)).trans
        (Y.ι₀.map_algebraMap _)).symm
      exact congrArg (algebraMap _ Y.P) (TwoChartTorsor.map_res C.i₀ φ' b)
    · have hx' := map_mem_weightFunctions r.hom₀ r.comm₀ hx
      refine (congrArg g'.toAlgHom (DFunLike.congr_fun j.comm₀ x)).symm.trans
        ((h' ω _ hx').trans ?_)
      refine Eq.trans ?_ ((congrArg Y.ι₀.toAlgHom (h₀ ω x hx)).trans (map_mul _ _ _)).symm
      refine congrArg₂ (· * ·) (apply_ι₀_paramHom Y _).symm ?_
      exact (congrArg g.map (DFunLike.congr_fun j.comm₀ x)).trans (DFunLike.congr_fun g.comm₀ _)
  · refine algHom_ext_of_hom j.hom₁ (fun b ↦ ?_)
      (algHom_ext_of_weightFunctions r.hom₁ fun ω x hx ↦ ?_)
    · refine (congrArg g'.toAlgHom ((T'.twist _).ι₁.map_algebraMap b)).trans
        ((g'.map_algebraMap _).trans ?_)
      refine Eq.trans ?_ ((congrArg Y.ι₁.toAlgHom (g₁.map_algebraMap b)).trans
        (Y.ι₁.map_algebraMap _)).symm
      exact congrArg (algebraMap _ Y.P) (TwoChartTorsor.map_res C.i₁ φ' b)
    · have hj := DFunLike.congr_fun j.comm₁ x
      refine (congrArg (fun z ↦ g'.toAlgHom (AffineTorsor.Hom.toAlgHom _ z)) hj).symm.trans
        ((apply_paramWord_of_scaled r hd hχ hv j hη (g := g.homOverlap) hX h'
          (map_mem_weightFunctions r.hom₁ r.comm₁ hx)).trans ?_)
      refine Eq.trans ?_ ((congrArg Y.ι₁.toAlgHom (h₁ ω x hx)).trans (map_mul _ _ _)).symm
      refine congrArg₂ (· * ·) (apply_ι₁_paramHom Y _).symm ?_
      exact (congrArg (fun z ↦ g.map (AffineTorsor.Hom.toAlgHom _ z)) hj).trans
        (DFunLike.congr_fun g.comm₁ _)

end Twist

section Scaling

variable {k H Λ B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [IsAddTorsionFree Λ] [CommRing B] [Algebra k B]
  {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : TwoChartTorsor H C B}
  {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B} (r : FamilyAlong π T U)
  {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The value of a one-parameter group of the torus at a number. -/
abbrev cocharacterValue (π : H →ₐc[k] AddMonoidAlgebra k Λ) (l : Λ →+ ℤ) (a : kˣ) : H →ₐ[k] k :=
  (AddMonoidAlgebra.lift k k Λ ((Units.coeHom k).comp
    ((zpowersHom kˣ a).comp l.toMultiplicative))).comp (π : H →ₐ[k] AddMonoidAlgebra k Λ)

/-- **The torus acts on a family twisted by exponentials** through its one-parameter groups: the
coefficient of a derivation of a weight has this weight, and the other parameters do not move.
Central points of the torus that do not move the coefficients act as automorphisms of the torsors.
-/
theorem exists_scaling_twist {N : ℕ} {c : Fin N → Fin N → H} {σ : Equiv.Perm (Fin N)}
    {μ : H →ₗ[k] k} (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)
    {m : ℕ} {χ : Fin m → Λ} (hχ : ∀ i, χ i ≠ 0)
    {v : Fin m → T.P.rows fun i j ↦ antipode k (d j i)} (hv : ∀ i, v i ∈ weightRows r.hom _ (χ i))
    {T' : TwoChartTorsor H C (MvPolynomial (Fin m) B)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin m) B)) T T')
    {η : Fin m → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r hd (hχ i) (hv i)).1 a)) :
    ∃ s : (Λ →+ ℤ) → ClassicalPrestack.Scaling (X := chartFamilies H C)
        (w := ⟨.of k (MvPolynomial (Fin m) B),
          T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))⟩),
      (∀ l i, MvPolynomial.X i ∈ (s l).functionWeight (l (χ i))) ∧
        (∀ l, ∀ x : B, MvPolynomial.C x ∈ (s l).functionWeight 0) ∧
          (∀ l l', (s l).Commutes (s l')) ∧
            (∀ (l : Λ →+ ℤ) (a : kˣ) (_ : ∀ i, a ^ l (χ i) = 1)
              (hz : IsCentralPoint (cocharacterValue π l a⁻¹)) {y : ChartFamily H C}
              (g : (⟨.of k (MvPolynomial (Fin m) B),
                T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))⟩ : ChartFamily H C) ⟶ y),
              (s l).smul (y := y) (Units.map (algebraMap k ((chartFamilies H C).p.obj y)) a) g =
                g ≫ ⟨𝟙 _, y.family.centralAut
                  (TwoChartTorsor.central_comp hz (Algebra.ofId k y.base))⟩) ∧
            ∀ (l : Λ →+ ℤ) {y : ChartFamily H C} (a : (y.base)ˣ)
              (g : (⟨.of k (MvPolynomial (Fin m) B),
                T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))⟩ : ChartFamily H C) ⟶ y),
              IsScaled r χ j ((zpowersHom _ a).comp l.toMultiplicative) g.map
                ((s l).smul (y := y) a g).map := by
  let w : ChartFamily H C := ⟨.of k (MvPolynomial (Fin m) B),
    T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))⟩
  let ε {S : Type u} [CommRing S] (l : Λ →+ ℤ) (a : Sˣ) : Multiplicative Λ →* Sˣ :=
    (zpowersHom Sˣ a).comp l.toMultiplicative
  have key (l : Λ →+ ℤ) (y : ChartFamily H C) (a : (y.base)ˣ) (g : w ⟶ y) :
      ∃ g' : w ⟶ y, IsScaled r χ j (ε l a) g.map g'.map := by
    obtain ⟨φ', g', h⟩ := exists_isScaled r hd hχ hv j hη hσ hc hμ htop g.map (ε l a)
    exact ⟨⟨CommAlgCat.ofHom φ', g'⟩, h⟩
  choose s hs using key
  have eq {l : Λ →+ ℤ} {y : ChartFamily H C} {a : (y.base)ˣ} {g g' : w ⟶ y}
      {ε' : Multiplicative Λ →* (y.base)ˣ} (h : IsScaled r χ j ε' g.map g'.map)
      (h' : ∀ x, ε' x = ε l a x) : s l y a g = g' := by
    obtain rfl := MonoidHom.ext h'
    exact ChartFamily.hom_ext_of_agrees ((hs l y a g).agrees h)
  have central (l : Λ →+ ℤ) (a : kˣ) (ha : ∀ i, a ^ l (χ i) = 1)
      (hz : IsCentralPoint (cocharacterValue π l a⁻¹)) {y : ChartFamily H C} (g : w ⟶ y) :
      s l y (Units.map (algebraMap k y.base : k →* y.base) a) g = g ≫ ⟨𝟙 _, y.family.centralAut
        (TwoChartTorsor.central_comp hz (Algebra.ofId k y.base))⟩ := by
    have hε (ω : Λ) : (ε l (Units.map (algebraMap k y.base : k →* y.base) a) (.ofAdd ω)).1 =
        algebraMap k y.base ↑(a ^ l ω) :=
      congrArg Units.val (map_zpow (Units.map (algebraMap k y.base : k →* y.base)) a _).symm
    have ht (ω : Λ) : AddMonoidAlgebra.lift k k Λ ((Units.coeHom k).comp
        ((zpowersHom kˣ a⁻¹).comp l.toMultiplicative)) (.single ω 1) = ↑(a ^ l (-ω)) := by
      simp
    have hz' := TwoChartTorsor.central_comp hz (Algebra.ofId k y.base)
    refine ChartFamily.hom_ext_of_agrees ((hs l y _ g).agrees
      ⟨fun _ ↦ rfl, fun i ↦ ?_, fun ω x hx ↦ ?_, fun ω x hx ↦ ?_, fun ω x hx ↦ ?_⟩)
    · rw [hε, ha, Units.val_one, map_one, one_mul]
      rfl
    · refine (centralAut_apply_map r.hom₀ j.hom₀ g.map.hom₀ hz
        (TwoChartTorsor.central_comp hz' _) (fun a ↦ by simp) hx).trans ?_
      rw [ht, hε, paramHom_algebraMap]
      rfl
    · refine (centralAut_apply_map r.hom₁ j.hom₁ g.map.hom₁ hz
        (TwoChartTorsor.central_comp hz' _) (fun a ↦ by simp) hx).trans ?_
      rw [ht, hε, paramHom_algebraMap]
      rfl
    · refine (centralAut_apply_map r.hom j.homOverlap g.map.homOverlap hz
        (TwoChartTorsor.central_comp hz' _) (fun a ↦ by simp) hx).trans ?_
      rw [ht, hε, paramHom_algebraMap]
      rfl
  exact ⟨fun l ↦ ⟨s l, fun y g ↦ eq isScaled_one fun x ↦ (one_zpow _).symm,
    fun y a b g ↦ eq ((hs l y b g).trans (hs l y a _)) fun x ↦ (mul_zpow a b _).symm,
    fun y z a g h ↦ (eq ((hs l y a g).comp h.map) fun x ↦
      map_zpow (Units.map (h.base.hom : y.base →* z.base)) a _).symm⟩,
    fun l i y a g ↦ (hs l y a g).apply_X i, fun l x y a g ↦ ((hs l y a g).apply_C x).trans
      (by rw [zpow_zero, Units.val_one, one_mul]; rfl),
    fun l l' y a b g ↦ ChartFamily.hom_ext_of_agrees (((hs l' y b g).trans (hs l y a _)).agrees
      (mul_comm (ε l' b) (ε l a) ▸ (hs l y a g).trans (hs l' y b _))),
    central, fun l y a g ↦ hs l y a g⟩

end Scaling

end SatakeTheory.CoarseFunctor
