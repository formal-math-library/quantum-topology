/-
Lemmas on peripheral elements of the fundamental group and on homotopically aperiodic
homeomorphisms.
-/
import Canon.Surface.HomotopicallyAperiodic
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Surface.PuncturedDisc

/-!
# Peripheral elements and homotopically aperiodic homeomorphisms: lemmas

Peripheral elements of the fundamental group,
`Homeomorph.IsHomotopicallyAperiodic.IsPeripheral`, are stable under
conjugation, changes of base point and homeomorphisms, and a compact space has none.

A homeomorphism is homotopically aperiodic, `Homeomorph.IsHomotopicallyAperiodic`, exactly when
no positive power of it carries a closed curve that is neither null-homotopic nor freely
homotopic into a punctured disc to a closed curve freely homotopic to it
(`Homeomorph.isHomotopicallyAperiodic_iff_forall_circle`).  From this: the property passes to
positive powers and to the inverse, it is invariant under conjugation in the group of
homeomorphisms, it only depends on the homotopy class of the homeomorphism, and it fails for a
homeomorphism of finite order as soon as some element is neither trivial nor peripheral.
-/

open Topology
open Homeomorph.IsHomotopicallyAperiodic (IsPeripheral)

namespace FundamentalGroup

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- A conjugate of a peripheral element is peripheral. -/
theorem _root_.Homeomorph.IsHomotopicallyAperiodic.IsPeripheral.of_isConj {x : S} {γ γ' : FundamentalGroup S x} (h : IsPeripheral γ)
    (hc : IsConj γ γ') : IsPeripheral γ' := by
  obtain ⟨f, hf, c, hc', hr⟩ := h
  exact ⟨f, hf, c, hc', hr.iff_isConj.2 hc⟩

/-- Changes of base point preserve and reflect peripheral elements. -/
theorem isPeripheral_mulEquivOfPath_iff {x y : S} (p : Path x y) {γ : FundamentalGroup S x} :
    IsPeripheral (fundamentalGroupMulEquivOfPath p γ) ↔ IsPeripheral γ := by
  constructor
  · rintro ⟨f, hf, c, hc, hr⟩
    exact ⟨f, hf, c, hc, (representsLoop_mulEquivOfPath_iff p).1 hr⟩
  · rintro ⟨f, hf, c, hc, hr⟩
    exact ⟨f, hf, c, hc, (representsLoop_mulEquivOfPath_iff p).2 hr⟩

/-- Homeomorphisms preserve and reflect peripheral elements. -/
theorem isPeripheral_map_homeomorph_iff (e : S ≃ₜ S') {x : S} {γ : FundamentalGroup S x} :
    IsPeripheral (map (e : C(S, S')) x γ) ↔ IsPeripheral γ := by
  constructor
  · rintro ⟨f, hf, c, hc, hr⟩
    refine ⟨e.symm ∘ f, e.symm.isClosedEmbedding.comp hf, (e.symm : C(S', S)).comp c,
      fun z => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hc z
      exact ⟨w, congrArg e.symm hw⟩
    · have hcc : (e : C(S, S')).comp ((e.symm : C(S', S)).comp c) = c := by
        ext z
        exact e.apply_symm_apply (c z)
      rw [← hcc] at hr
      exact (representsLoop_map_homeomorph_iff e).1 hr
  · rintro ⟨f, hf, c, hc, hr⟩
    refine ⟨e ∘ f, e.isClosedEmbedding.comp hf, (e : C(S, S')).comp c, fun z => ?_, hr.map _⟩
    obtain ⟨w, hw⟩ := hc z
    exact ⟨w, congrArg e hw⟩

/-- A compact space has no peripheral element. -/
theorem not_isPeripheral_of_compactSpace [CompactSpace S] {x : S} (γ : FundamentalGroup S x) :
    ¬ IsPeripheral γ := by
  rintro ⟨f, hf, -⟩
  exact PuncturedDisc.not_compactSpace hf.compactSpace

/-- Two closed curves represented by one element of the fundamental group are freely
homotopic. -/
theorem RepresentsLoop.homotopic_of_representsLoop {x : S} {g : FundamentalGroup S x}
    {c c' : C(Circle, S)} (h : RepresentsLoop g c) (h' : RepresentsLoop g c') :
    c.Homotopic c' := by
  obtain ⟨p, ℓ, hg, hp, hℓ⟩ := representsLoop_iff_exists_homotopic.1 h
  obtain ⟨p', ℓ', hg', hp', hℓ'⟩ := representsLoop_iff_exists_homotopic.1 h'
  have hpp' : p.Homotopic p' := Path.Homotopic.Quotient.exact (hg.symm.trans hg')
  exact (hℓ.symm.trans (homotopic_of_path_homotopic hpp' (fun t => (hp t).symm)
    fun t => (hp' t).symm)).trans hℓ'

end FundamentalGroup

namespace Homeomorph

open FundamentalGroup

variable {S : Type*} [TopologicalSpace S]

/-- A homeomorphism `φ` is homotopically aperiodic exactly when, for every `n > 0`, the closed
curve `φⁿ ∘ c` is not freely homotopic to `c`, for every closed curve `c` that is neither
null-homotopic nor freely homotopic to a closed curve in a punctured disc: the image of a closed
embedding of the closed unit disc without its centre. -/
theorem isHomotopicallyAperiodic_iff_forall_circle (φ : S ≃ₜ S) :
    φ.IsHomotopicallyAperiodic ↔ ∀ n : ℕ, 0 < n → ∀ c : C(Circle, S), ¬ c.Nullhomotopic →
      (¬ ∃ f : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → S, IsClosedEmbedding f ∧
        ∃ c' : C(Circle, S), (∀ z, c' z ∈ Set.range f) ∧ c.Homotopic c') →
      ¬ (((φ ^ n : S ≃ₜ S) : C(S, S)).comp c).Homotopic c := by
  constructor
  · intro h n hn c hnull hper hhom
    have hγ : RepresentsLoop (circleClass c) c := representsLoop_circleClass c
    have hne : circleClass c ≠ 1 := fun h1 => hnull (hγ.eq_one_iff_nullhomotopic.1 h1)
    have hnper : ¬ IsPeripheral (circleClass c) := by
      rintro ⟨f, hf, c', hc', hr⟩
      exact hper ⟨f, hf, c', hc', hγ.homotopic_of_representsLoop hr⟩
    have h2 : RepresentsLoop (map ((φ ^ n : S ≃ₜ S) : C(S, S)) (c 1) (circleClass c)) c :=
      (hγ.map _).of_homotopic hhom
    obtain ⟨q, -⟩ := id h2
    exact h n hn (c 1) (circleClass c) hne hnper q
      (hγ.isConj ((representsLoop_mulEquivOfPath_iff q).2 h2))
  · intro H n hn x γ hne hnper p hconj
    obtain ⟨c, hc⟩ := exists_representsLoop_self γ
    refine H n hn c (fun hnull => hne (hc.eq_one_iff_nullhomotopic.2 hnull)) ?_ ?_
    · rintro ⟨f, hf, c', hc', hcc'⟩
      exact hnper ⟨f, hf, c', hc', hc.of_homotopic hcc'⟩
    · have h2 : RepresentsLoop (fundamentalGroupMulEquivOfPath p
          (map ((φ ^ n : S ≃ₜ S) : C(S, S)) x γ)) (((φ ^ n : S ≃ₜ S) : C(S, S)).comp c) :=
        (representsLoop_mulEquivOfPath_iff p).2 (hc.map _)
      exact (h2.iff_isConj.2 hconj.symm).homotopic_of_representsLoop hc

/-- A positive power of a homotopically aperiodic homeomorphism is homotopically aperiodic. -/
theorem IsHomotopicallyAperiodic.pow {φ : S ≃ₜ S} (h : φ.IsHomotopicallyAperiodic) {k : ℕ}
    (hk : 0 < k) : (φ ^ k).IsHomotopicallyAperiodic := by
  intro n hn x γ hne hnper
  rw [← pow_mul]
  exact h (k * n) (Nat.mul_pos hk hn) x γ hne hnper

/-- The inverse of a homotopically aperiodic homeomorphism is homotopically aperiodic. -/
theorem IsHomotopicallyAperiodic.inv {φ : S ≃ₜ S} (h : φ.IsHomotopicallyAperiodic) :
    φ⁻¹.IsHomotopicallyAperiodic := by
  rw [isHomotopicallyAperiodic_iff_forall_circle] at h ⊢
  intro n hn c hnull hper hhom
  refine h n hn c hnull hper ?_
  have h1 := ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl ((φ ^ n : S ≃ₜ S) : C(S, S))) hhom
  have h2 : ((φ ^ n : S ≃ₜ S) : C(S, S)).comp
      (((φ⁻¹ ^ n : S ≃ₜ S) : C(S, S)).comp c) = c := by
    ext z
    show (φ ^ n) ((φ⁻¹ ^ n) (c z)) = c z
    rw [← Homeomorph.mul_apply, inv_pow, mul_inv_cancel, Homeomorph.one_apply]
  rw [h2] at h1
  exact h1.symm

/-- Conjugation in the group of homeomorphisms preserves homotopically aperiodic
homeomorphisms. -/
theorem IsHomotopicallyAperiodic.conj {φ : S ≃ₜ S} (h : φ.IsHomotopicallyAperiodic)
    (ψ : S ≃ₜ S) : (ψ * φ * ψ⁻¹).IsHomotopicallyAperiodic := by
  rw [isHomotopicallyAperiodic_iff_forall_circle] at h ⊢
  intro n hn c hnull hper hhom
  have hc : (ψ : C(S, S)).comp (((ψ⁻¹ : S ≃ₜ S) : C(S, S)).comp c) = c := by
    ext z
    show ψ (ψ⁻¹ (c z)) = c z
    rw [← Homeomorph.mul_apply, mul_inv_cancel, Homeomorph.one_apply]
  refine h n hn (((ψ⁻¹ : S ≃ₜ S) : C(S, S)).comp c) (fun hn' => hnull ?_) (fun hp => hper ?_) ?_
  · rw [← hc]
    exact hn'.comp_right _
  · obtain ⟨f, hf, c', hc', hcc'⟩ := hp
    refine ⟨ψ ∘ f, ψ.isClosedEmbedding.comp hf, (ψ : C(S, S)).comp c', fun z => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hc' z
      exact ⟨w, congrArg ψ hw⟩
    · have h1 := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (ψ : C(S, S))) hcc'
      rwa [hc] at h1
  · have h1 := ContinuousMap.Homotopic.comp
      (ContinuousMap.Homotopic.refl ((ψ⁻¹ : S ≃ₜ S) : C(S, S))) hhom
    have h2 : ((ψ⁻¹ : S ≃ₜ S) : C(S, S)).comp ((((ψ * φ * ψ⁻¹) ^ n : S ≃ₜ S) : C(S, S)).comp c) =
        ((φ ^ n : S ≃ₜ S) : C(S, S)).comp (((ψ⁻¹ : S ≃ₜ S) : C(S, S)).comp c) := by
      ext z
      show ψ⁻¹ (((ψ * φ * ψ⁻¹) ^ n) (c z)) = (φ ^ n) (ψ⁻¹ (c z))
      rw [conj_pow, Homeomorph.mul_apply, Homeomorph.mul_apply, ← Homeomorph.mul_apply ψ⁻¹ ψ,
        inv_mul_cancel, Homeomorph.one_apply]
    rwa [h2] at h1

/-- A homeomorphism is homotopically aperiodic exactly when its conjugates in the group of
homeomorphisms are. -/
theorem isHomotopicallyAperiodic_conj_iff (φ ψ : S ≃ₜ S) :
    (ψ * φ * ψ⁻¹).IsHomotopicallyAperiodic ↔ φ.IsHomotopicallyAperiodic := by
  refine ⟨fun h => ?_, fun h => h.conj ψ⟩
  have h1 := h.conj ψ⁻¹
  have h2 : ψ⁻¹ * (ψ * φ * ψ⁻¹) * ψ⁻¹⁻¹ = φ := by group
  rwa [h2] at h1

/-- The powers of two homotopic homeomorphisms are homotopic. -/
theorem homotopic_pow {φ φ' : S ≃ₜ S} (h : (φ : C(S, S)).Homotopic (φ' : C(S, S))) (n : ℕ) :
    ((φ ^ n : S ≃ₜ S) : C(S, S)).Homotopic ((φ' ^ n : S ≃ₜ S) : C(S, S)) := by
  induction n with
  | zero => exact ContinuousMap.Homotopic.refl _
  | succ n ih =>
    have h1 := ContinuousMap.Homotopic.comp ih h
    have e : ∀ χ : S ≃ₜ S, ((χ ^ (n + 1) : S ≃ₜ S) : C(S, S)) =
        ((χ ^ n : S ≃ₜ S) : C(S, S)).comp (χ : C(S, S)) := by
      intro χ
      ext z
      show (χ ^ (n + 1)) z = (χ ^ n) (χ z)
      rw [pow_succ, Homeomorph.mul_apply]
    rwa [← e, ← e] at h1

/-- Being homotopically aperiodic only depends on the homotopy class of the homeomorphism: two
homeomorphisms that are homotopic as maps, for instance isotopic ones, are homotopically
aperiodic together. -/
theorem isHomotopicallyAperiodic_congr {φ φ' : S ≃ₜ S}
    (h : (φ : C(S, S)).Homotopic (φ' : C(S, S))) :
    φ.IsHomotopicallyAperiodic ↔ φ'.IsHomotopicallyAperiodic := by
  have key : ∀ {χ χ' : S ≃ₜ S}, (χ : C(S, S)).Homotopic (χ' : C(S, S)) →
      χ.IsHomotopicallyAperiodic → χ'.IsHomotopicallyAperiodic := by
    intro χ χ' hχ hap
    rw [isHomotopicallyAperiodic_iff_forall_circle] at hap ⊢
    intro n hn c hnull hper hhom
    exact hap n hn c hnull hper (((homotopic_pow hχ n).comp
      (ContinuousMap.Homotopic.refl c)).trans hhom)
  exact ⟨key h, key h.symm⟩

/-- A homeomorphism of finite order is not homotopically aperiodic, as soon as some element of a
fundamental group is neither trivial nor peripheral. -/
theorem not_isHomotopicallyAperiodic_of_pow_eq_one {φ : S ≃ₜ S} {k : ℕ} (hk : 0 < k)
    (hφ : φ ^ k = 1) {x : S} {γ : FundamentalGroup S x} (hne : γ ≠ 1)
    (hnper : ¬ IsPeripheral γ) : ¬ φ.IsHomotopicallyAperiodic := by
  intro h
  have h1 := h k hk x γ hne hnper
  rw [hφ] at h1
  have h2 : fundamentalGroupMulEquivOfPath (Path.refl x)
      (map ((1 : S ≃ₜ S) : C(S, S)) x γ) = γ :=
    (fundamentalGroupMulEquivOfPath_refl _).trans (map_id_apply x γ)
  exact h1 (Path.refl x) (h2.symm ▸ IsConj.refl γ)

/-- On a path-connected space one base point is enough: a homeomorphism `φ` is homotopically
aperiodic exactly when, for every `n > 0`, the automorphism `φⁿ_*` of the fundamental group at a
given base point `x₀`, formed with any path from `φⁿ(x₀)` to `x₀`, sends no element that is
neither trivial nor peripheral to a conjugate of itself. -/
theorem isHomotopicallyAperiodic_iff_basePoint [PathConnectedSpace S] (φ : S ≃ₜ S) (x₀ : S) :
    φ.IsHomotopicallyAperiodic ↔ ∀ n : ℕ, 0 < n → ∀ γ : FundamentalGroup S x₀, γ ≠ 1 →
      ¬ IsPeripheral γ → ∀ p : Path ((φ ^ n) x₀) x₀,
        ¬ IsConj γ (fundamentalGroupMulEquivOfPath p
          (map ((φ ^ n : S ≃ₜ S) : C(S, S)) x₀ γ)) := by
  refine ⟨fun h n hn γ hne hnper p => h n hn x₀ γ hne hnper p, fun H => ?_⟩
  rw [isHomotopicallyAperiodic_iff_forall_circle]
  intro n hn c hnull hper hhom
  obtain ⟨γ, hγ⟩ := exists_representsLoop x₀ c
  have hne : γ ≠ 1 := fun h1 => hnull (hγ.eq_one_iff_nullhomotopic.1 h1)
  have hnper : ¬ IsPeripheral γ := by
    rintro ⟨f, hf, c', hc', hr⟩
    exact hper ⟨f, hf, c', hc', hγ.homotopic_of_representsLoop hr⟩
  have h2 : RepresentsLoop (map ((φ ^ n : S ≃ₜ S) : C(S, S)) x₀ γ) c :=
    (hγ.map _).of_homotopic hhom
  exact H n hn γ hne hnper (PathConnectedSpace.somePath _ _)
    (hγ.isConj ((representsLoop_mulEquivOfPath_iff _).2 h2))

end Homeomorph
