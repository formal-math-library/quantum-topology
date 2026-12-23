/-
The scalar of Kuperberg's invariant as a function of the framing.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FramedClass
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.NamedReading
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.UniqueScalar

/-!
# A change of the framing by degree `n` multiplies the scalar by `qⁿ`

Two framings of a connected closed oriented three-manifold which differ by the rotations of a map
to the unit quaternions have framing numbers whose difference is four times the degree of the map.
Their scalars differ by the same power of the number `q = α(a)` of the phase elements.

## Main results

* `Supplements.FramingPower.exists_isFramedValue_of_isFramedIn`: a framed diagram of positive
  genus carries a framing of every degree, whose scalar is that of the diagram times a power of `q`.
* `Supplements.FramingPower.smul_id_eq_of_isFramedValue`: the law for all framings.
-/

open CategoryTheory MonoidalCategory Function Manifold Manifold3.KKT Kuperberg
open FurtherProofs.KuperbergFramed
open AdditionalLemmas.Hennings (contraction qUnit signScalar)
open scoped Manifold ContDiff Quaternion

universe v u

noncomputable section

namespace Supplements.FramingPower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {k : Type*} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {H₁ H₂ : Set M} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : VecThree → M}

omit [CompactSpace M] in
/-- The code of a framed Heegaard diagram is a reading of its circles: the angles of the framing
along the circles give the exponents of the antipode and of the tilt at every crossing. -/
theorem isReading_of_isFramedHeegaardCode {X : Type*} {lower upper : Fin g → ℝ × List X}
    {n t : X → ℤ} (hc : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    ∃ ϑl ψl ϑu ψu : Fin g → ℝ → ℝ, IsReading α β ϑl ψl ϑu ψu (fun i => (lower i).2)
      (fun j => (upper j).2) n t := by
  obtain ⟨_, ϑl, ψl, ϑu, ψu, -, -, _, i, j, s, u, hx, hinj, hall, hlow, hupp⟩ :=
    isFramedHeegaardCode_iff.1 hc
  refine ⟨ϑl, ψl, ϑu, ψu, i, j, s, u, fun x => ?_, hinj, hall, hlow, hupp⟩
  obtain ⟨hs, hu, hp, -, -, hn, -, ht⟩ := hx x
  exact ⟨hs, hu, hp, by linarith, by linarith, ht⟩

/-- A framing in which a diagram of positive genus is framed can be turned by a map to the unit
quaternions of any degree `n`, so that the diagram is framed again. The framing number grows by
`4 n`, and the scalar is multiplied by `qⁿ`. -/
theorem exists_isFramedValue_of_isFramedIn (hF : IsFramedIn o F H₁ H₂ α β χ) (hg : 0 < g) (n : ℤ)
    {p : ℝ} (hp : HasFramingNumber o F p) (hk : Surjective fun a : k => a • 𝟙 (𝟙_ C)) :
    ∃ (q : M → ℍ[ℝ]) (z z' : k), Continuous q ∧ (∀ x, Quaternion.normSq (q x) = 1) ∧
      HasFramingNumber o (frameMul F fun x => rotor (q x)) (p + 4 * n) ∧
      P.IsFramedValue k o F z ∧ P.IsFramedValue k o (frameMul F fun x => rotor (q x)) z' ∧
      z' • 𝟙 (𝟙_ C) = ((qUnit P ^ n : (End (𝟙_ C))ˣ) : End (𝟙_ C)) ≫ (z • 𝟙 (𝟙_ C)) := by
  obtain ⟨hF, c, lower, upper, m, t, hc⟩ := hF
  obtain ⟨ϑl, ψl, ϑu, ψu, hR⟩ := isReading_of_isFramedHeegaardCode hc
  obtain ⟨i, j, hi, hj⟩ : ∃ i j : Fin c → Fin g, (∀ p, ∀ x ∈ (lower p).2, i x = p) ∧
      ∀ p, ∀ x ∈ (upper p).2, j x = p := by
    obtain ⟨i, j, _, _, _, _, _, hi, hj⟩ := id hR
    exact ⟨i, j, fun p x hx => ((hi p).2 x).1 hx, fun p x hx => ((hj p).2 x).1 hx⟩
  set e : Fin g → ℤ := Pi.single ⟨0, hg⟩ n with he
  obtain ⟨q, hq, hq1, hG, hGp, hGn⟩ := exists_spirals hc hF e
    (n' := fun x => m x + 2 * e (j x)) (t' := fun x => t x - e (j x)) fun j₀ x hx => by
      rw [hj j₀ x hx]
      exact ⟨rfl, rfl⟩
  have hsum : ∑ j, e j = n := by rw [he, Finset.sum_pi_single', if_pos (Finset.mem_univ _)]
  obtain ⟨el, mu, hel, hmu⟩ := exists_int_of_isFramedHeegaardCode hc
  classical
  set σ := signScalar L (if IsSignOrdered o H₁ H₂ α β then 1 else -1) with hσ
  obtain ⟨z, hz⟩ := hk (σ * contraction P (List.ofFn fun i => (el i, (lower i).2))
    (List.ofFn fun j => (mu j, (upper j).2)) (fun x => m x + 1) t)
  obtain ⟨z', hz'⟩ := hk (σ * contraction P (List.ofFn fun i => (el i, (lower i).2))
    (List.ofFn fun j => (mu j, (upper j).2)) (fun x => m x + 2 * e (j x) + 1)
    fun x => t x - e (j x))
  refine ⟨q, z, z', hq, hq1, ?_,
    isFramedValue_of_isFramedHeegaardCode hk (.refl hc.1) hF hc hel hmu hz,
    isFramedValue_of_isFramedHeegaardCode hk (.refl hG.1) hGp hG hel hmu hz', ?_⟩
  · have h1 := hGn p hp
    rwa [hsum] at h1
  · have h1 := hR.contraction_add (P := P) hi hj el mu (fun _ => 0) (fun _ => 0) e fun p => -e p
    simp only [zero_add, add_zero, hsum, ← sub_eq_add_neg] at h1
    refine hz'.trans (Eq.trans (Eq.trans (congrArg (σ * ·) (Eq.trans ?_ h1))
      (mul_assoc σ _ _).symm) (congrArg _ hz.symm))
    congr 1
    funext x
    ring

/-- **The scalar of a framing of another degree.** Let `F` be a framing of a connected closed
oriented three-manifold, and turn it at every point by the rotation of a unit quaternion. If the
framing number grows by `4 n`, so that the map to the unit quaternions has degree `n`, then the
scalar of Kuperberg's invariant is multiplied by `qⁿ`. -/
theorem smul_id_eq_of_isFramedValue [ConnectedSpace M] (hk : Bijective fun a : k => a • 𝟙 (𝟙_ C))
    {q : M → ℍ[ℝ]} (hq : Continuous q) (hq1 : ∀ x, Quaternion.normSq (q x) = 1) {p : ℝ} {n : ℤ}
    (hp : HasFramingNumber o F p)
    (hp' : HasFramingNumber o (frameMul F fun x => rotor (q x)) (p + 4 * n)) {z z' : k}
    (hz : P.IsFramedValue k o F z)
    (hz' : P.IsFramedValue k o (frameMul F fun x => rotor (q x)) z') :
    z' • 𝟙 (𝟙_ C) = ((qUnit P ^ n : (End (𝟙_ C))ˣ) : End (𝟙_ C)) ≫ (z • 𝟙 (𝟙_ C)) := by
  obtain ⟨F₀, g, H₁, H₂, α, β, χ, hg, h₀⟩ := exists_isFramedIn o
  obtain ⟨G, hFG, hG⟩ := h₀.exists_framingHomotopic hg hp.isFraming
  obtain ⟨q', w, w', hq', hq1', hn, hw, hw', h⟩ :=
    exists_isFramedValue_of_isFramedIn (P := P) (k := k) hG hg n (hp.congr hFG) hk.2
  have hdet : ∀ x, 0 < (rotor (q' x)).det := fun x => by
    rw [det_rotor, hq1', one_pow]
    exact one_pos
  have hc := framingHomotopic_frameMul_const hFG (continuous_rotor.comp hq') hdet
  have hs1 (x) : Quaternion.normSq (star (q' x) * q x) = 1 := by
    rw [map_mul, Quaternion.normSq_star, hq1', hq1, one_mul]
  have hs : frameMul (frameMul F fun x => rotor (q' x)) (fun x => rotor (star (q' x) * q x)) =
      frameMul F fun x => rotor (q x) := by
    rw [frameMul_rotor_frameMul hq1' hs1]
    simp only [← mul_assoc, Quaternion.self_mul_star, hq1', Quaternion.coe_one, one_mul]
  rw [← hs] at hp' hz'
  obtain ⟨m, hm, hFF⟩ := (hn.congr hc.symm).exists_int (hq'.star.mul hq) hs1 hp'
  have hm0 : m = 0 := by
    have : (m : ℝ) = 0 := by linarith
    exact_mod_cast this
  have hu : ∀ {E E' : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {a b : k},
      P.IsFramedValue k o E a → P.IsFramedValue k o E' b → FramingHomotopic o E E' → a = b := by
    intro E E' a b ha hb hE
    obtain ⟨E₁, G₁, g₁, A₁, A₂, α₁, β₁, hE₁, h₁⟩ := hb
    exact isFramedValue_unique (X := { carrier := M, orientation := o.toOther }) hk.1 ha
      ⟨E₁, G₁, g₁, A₁, A₂, α₁, β₁, hE.trans hE₁, h₁⟩
  rw [hu hz hw hFG, ← hu hw' hz' (hc.symm.trans (hFF hm0)), h]

end Supplements.FramingPower
