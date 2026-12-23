/-
Cuts seen among the cosets of a subgroup.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Averaging
import Canon.Lemmas.LowDimensionalTopology.Lerf.Pattern
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Cuts among cosets

Let `Ω` be a finite set of cosets of `H` with at most `A` exits and `L` a linked set invariant
under `H`.  The preimage of `Ω` is invariant, its boundary meets at most `A` cosets, and the image
of the side of a cut changes along a step exactly where the image of the class is crossed.

## Main results

* `LowDimensionalTopology.image_boundary_preimage`: the boundary upstairs lies over that downstairs.
* `LowDimensionalTopology.FarCut.side_mul_stab`: the stabiliser of the class fixes the side.
* `LowDimensionalTopology.FarCut.mem_stab_of_mem_side`: the image of the side is the quotient by it.
* `LowDimensionalTopology.FarCut.notMem_side_of_near`: points nearer to the base are outside.
* `LowDimensionalTopology.FarCut.exists_radius`: the class is at bounded distance from the base.
* `LowDimensionalTopology.FarCut.image_step_iff`: crossings downstairs.
-/

open scoped Classical

namespace LowDimensionalTopology

variable {K : Type*} [Group K] {S : Finset K} {ρ : ℕ} {L : Set K} {H : Subgroup K}

/-- A preimage is invariant. -/
theorem image_mul_right_preimage (Ω : Set (K ⧸ H)) {h : K} (hh : h ∈ H) :
    (· * h) '' ((QuotientGroup.mk : K → K ⧸ H) ⁻¹' Ω) = QuotientGroup.mk ⁻¹' Ω := by
  have key : ∀ g : K, ((g * h⁻¹ : K) : K ⧸ H) = g := fun g => QuotientGroup.eq.2 (by simpa using hh)
  ext g
  simp [Set.image_mul_right, key]

/-- The boundary upstairs lies over the boundary downstairs. -/
theorem image_boundary_preimage (S : Finset K) (Ω : Set (K ⧸ H)) :
    (QuotientGroup.mk : K → K ⧸ H) '' boundary S (QuotientGroup.mk ⁻¹' Ω) ⊆
      Prod.snd '' exits S Ω := by
  rintro _ ⟨g, ⟨hg, s, hs, hsg⟩, rfl⟩
  exact ⟨(s, (g : K ⧸ H)), ⟨hs, hg, hsg⟩, rfl⟩

/-- The boundary of a finite set meets no more cosets than it has exits. -/
theorem ncard_image_le_exits (S : Finset K) {Ω : Set (K ⧸ H)} (hΩ : Ω.Finite) {T : Set K}
    (hT : T ⊆ boundary S (QuotientGroup.mk ⁻¹' Ω)) :
    ((QuotientGroup.mk : K → K ⧸ H) '' T).Finite ∧
      ((QuotientGroup.mk : K → K ⧸ H) '' T).ncard ≤ (exits S Ω).ncard := by
  have h := (Set.image_mono hT).trans (image_boundary_preimage S Ω)
  have hfin := (finite_exits S hΩ).image Prod.snd
  exact ⟨hfin.subset h, (Set.ncard_le_ncard h hfin).trans (Set.ncard_image_le (finite_exits S hΩ))⟩

namespace FarCut

variable {c : FarCut S ρ L}

/-- The stabiliser of the class fixes the side. -/
theorem side_mul_stab (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g)
    (hne : L.Nonempty) (hΩ : ∀ h ∈ H, (· * h) '' c.set = c.set)
    (hL : ∀ h ∈ H, (· * h) '' L = L) {u : K} (hu : u ∈ c.stab H) :
    (· * u) '' c.side = c.side := by
  have h1 : IsSide S c.set (component S ρ c.set c.pt) ((· * u) '' c.side) := by
    have := c.isSide.image_mul_right u
    rwa [hΩ u hu.1, show (· * u) '' component S ρ c.set c.pt = component S ρ c.set c.pt from hu.2]
      at this
  refine (h1.eq_or_eq_compl hgen c.isSide).elim Eq.symm fun hc => absurd hc ?_
  obtain ⟨x, hx⟩ := hne
  intro hc
  have hx1 : x ∉ (· * u) '' c.side :=
    Set.disjoint_left.1 (c.translate u (hL u hu.1)).disjoint_side hx
  exact Set.disjoint_left.1 c.disjoint_side hx (hc ▸ hx1)

/-- Two points of the side in one coset differ by the stabiliser. -/
theorem mem_stab_of_mem_side (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g)
    (hne : L.Nonempty) (hρ : 1 ≤ ρ) (hΩ : ∀ h ∈ H, (· * h) '' c.set = c.set)
    (hL : ∀ h ∈ H, (· * h) '' L = L) {z h : K} (hh : h ∈ H) (hz : z ∈ c.side)
    (hzh : z * h ∈ c.side) : h ∈ c.stab H := by
  by_contra hns
  exact Set.disjoint_left.1 (disjoint_translate hgen hne hρ c hΩ hL hh hns) hzh ⟨z, hz, rfl⟩

/-- The class of a cut keeps away from the base. -/
def IsFar (c : FarCut S ρ L) (R : ℕ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ c.cls, ¬ Near S R x y

theorem IsFar.mono {R R' : ℕ} (h : c.IsFar R) (hR : R' ≤ R) : c.IsFar R' :=
  fun x hx y hy hn => h x hx y hy (hn.mono hR)

/-- Points nearer to the base than the class lie outside the side. -/
theorem notMem_side_of_near {R r : ℕ} (hfar : c.IsFar R) (hr : r ≤ R) {x g : K} (hx : x ∈ L)
    (h : Near S r x g) : g ∉ c.side := by
  obtain ⟨l, hl, hlen, rfl⟩ := h
  rw [c.isSide.mem_iff_of_walk hl fun i hi =>
    hfar x hx _ hi ((near_endPoint_take hl hlen x i).mono hr)]
  exact Set.disjoint_left.1 c.disjoint_side hx

/-- The class is at bounded distance from the base. -/
theorem exists_radius (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g)
    (hne : L.Nonempty) (hL : ∀ h ∈ H, (· * h) '' L = L)
    (hfin : ((QuotientGroup.mk : K → K ⧸ H) '' c.cls).Finite) :
    ∃ r, ∀ y ∈ c.cls, ∀ h ∈ H, ∃ x ∈ L, Near S r x (y * h) := by
  obtain ⟨a, ha⟩ := hne
  choose l hl hle using fun q : K ⧸ H => exists_walk hgen a q.out
  refine ⟨hfin.toFinset.sup fun q => (l q).length, fun y hy h hh => ?_⟩
  set q : K ⧸ H := QuotientGroup.mk y
  have hq : q.out⁻¹ * (y * h) ∈ H := by
    rw [← mul_assoc]
    exact mul_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' q)) hh
  refine ⟨a * (q.out⁻¹ * (y * h)), hL _ hq ▸ ⟨a, ha, rfl⟩, ?_⟩
  have h1 : Near S (hfin.toFinset.sup fun q => (l q).length) a q.out :=
    ⟨l q, hl q, Finset.le_sup (f := fun q => (l q).length)
      (hfin.mem_toFinset.2 ⟨y, hy, rfl⟩), hle q⟩
  simpa using h1.mul_right (q.out⁻¹ * (y * h))

/-- Along a step the image of the side changes exactly where the image of the class is crossed. -/
theorem image_step_iff (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g)
    (hne : L.Nonempty) (hρ : 1 ≤ ρ) {Ω : Set (K ⧸ H)} (hset : c.set = QuotientGroup.mk ⁻¹' Ω)
    (hL : ∀ h ∈ H, (· * h) '' L = L) {s : K} (hs : s ∈ S) (y : K ⧸ H) :
    ((y ∈ QuotientGroup.mk '' c.side ↔ s • y ∉ QuotientGroup.mk '' c.side) ↔
      (y ∈ Ω ∧ s • y ∉ Ω ∧ y ∈ QuotientGroup.mk '' c.cls) ∨
        (y ∉ Ω ∧ s • y ∈ Ω ∧ s • y ∈ QuotientGroup.mk '' c.cls)) := by
  have hΩ : ∀ h ∈ H, (· * h) '' c.set = c.set := fun h hh => by
    rw [hset, image_mul_right_preimage Ω hh]
  induction y using QuotientGroup.induction_on with
  | H g =>
    have hsmul : s • ((g : K) : K ⧸ H) = ((s * g : K) : K ⧸ H) := rfl
    have hlift : ∀ (x : K) (T : Set K),
        (x : K ⧸ H) ∈ QuotientGroup.mk '' T ↔ ∃ h ∈ H, x * h ∈ T := fun x T =>
      ⟨fun ⟨z, hz, hzx⟩ => ⟨x⁻¹ * z, QuotientGroup.eq.1 hzx.symm, by simpa using hz⟩,
        fun ⟨h, hh, hxh⟩ => ⟨_, hxh, QuotientGroup.eq.2 (by simpa using inv_mem hh)⟩⟩
    have hmem : ∀ (x : K), ∀ h ∈ H, ((x : K ⧸ H) ∈ Ω ↔ x * h ∈ c.set) := fun x h hh => by
      rw [mul_mem_set_iff hΩ hh, hset, Set.mem_preimage]
    have hsame : ∀ h₀ ∈ H, ∀ h₁ ∈ H, Crosses c.set c.cls s (g * h₀) →
        Crosses c.set c.cls s (g * h₁) → h₀⁻¹ * h₁ ∈ c.stab H := by
      intro h₀ hh₀ h₁ hh₁ e₀ e₁
      have hin : g * h₀ ∈ c.set ↔ g * h₁ ∈ c.set := (hmem g h₀ hh₀).symm.trans (hmem g h₁ hh₁)
      rcases e₀ with ⟨a, -, x⟩ | ⟨a, -, x⟩ <;> rcases e₁ with ⟨b, -, x'⟩ | ⟨b, -, x'⟩
      · exact mem_stab_of_mul_mem_cls hΩ (mul_mem (inv_mem hh₀) hh₁) x
          (by simpa [mul_assoc] using x')
      · exact absurd (hin.1 a) b
      · exact absurd (hin.2 b) a
      · exact mem_stab_of_mul_mem_cls hΩ (mul_mem (inv_mem hh₀) hh₁) x
          (by simpa [mul_assoc] using x')
    have hinv : ∀ (x : K) (h₀ h₁ : K), h₀⁻¹ * h₁ ∈ c.stab H →
        (x * h₁ ∈ c.side ↔ x * h₀ ∈ c.side) := fun x h₀ h₁ hu => by
      have e := side_mul_stab hgen hne hΩ hL hu
      refine Iff.trans ?_ ((mul_left_injective (h₀⁻¹ * h₁)).mem_set_image (s := c.side))
      rw [e]
      simp [mul_assoc]
    rw [hsmul, hlift g c.side, hlift (s * g) c.side, hlift g c.cls, hlift (s * g) c.cls]
    constructor
    · intro hiff
      obtain ⟨h, hh, hcr⟩ : ∃ h ∈ H, (g * h ∈ c.side ↔ s * (g * h) ∉ c.side) := by
        by_cases hg : ∃ h ∈ H, g * h ∈ c.side
        · obtain ⟨h, hh, hgh⟩ := hg
          exact ⟨h, hh, iff_of_true hgh fun h' => hiff.1 ⟨h, hh, hgh⟩ ⟨h, hh, by
            rwa [← mul_assoc] at h'⟩⟩
        · obtain ⟨h, hh, hgh⟩ := not_not.1 (mt hiff.2 hg)
          exact ⟨h, hh, iff_of_false (fun h' => hg ⟨h, hh, h'⟩) (not_not.2 (by
            rwa [← mul_assoc]))⟩
      rw [hmem g h hh, hmem (s * g) h hh]
      rcases (c.isSide s hs (g * h)).1 hcr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, by rwa [mul_assoc], h, hh, h3⟩
      · exact Or.inr ⟨h1, by rwa [mul_assoc], h, hh, by rwa [mul_assoc]⟩
    · intro hor
      obtain ⟨h₀, hh₀, hcr⟩ : ∃ h ∈ H, Crosses c.set c.cls s (g * h) := by
        rcases hor with ⟨h1, h2, h, hh, h3⟩ | ⟨h1, h2, h, hh, h3⟩ <;> refine ⟨h, hh, ?_⟩ <;>
          rw [hmem g h hh] at h1 <;> rw [hmem (s * g) h hh] at h2 <;> rw [mul_assoc] at h2
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, by rwa [← mul_assoc]⟩
      have h0 := (c.isSide s hs (g * h₀)).2 hcr
      -- the other end is over the side through no other lift
      have huniq : ∀ h₁ ∈ H, (g * h₁ ∈ c.side ∨ s * (g * h₁) ∈ c.side) →
          h₀⁻¹ * h₁ ∈ c.stab H := by
        intro h₁ hh₁ hor
        by_cases hc₁ : Crosses c.set c.cls s (g * h₁)
        · exact hsame h₀ hh₀ h₁ hh₁ hcr hc₁
        · have hboth := c.isSide.mem_iff hs hc₁
          have hu := mul_mem (inv_mem hh₀) hh₁
          by_cases hg0 : g * h₀ ∈ c.side
          · exact mem_stab_of_mem_side hgen hne hρ hΩ hL hu hg0
              (by simpa [mul_assoc] using hor.elim id hboth.1)
          · exact mem_stab_of_mem_side hgen hne hρ hΩ hL hu (not_not.1 (mt h0.2 hg0))
              (by simpa [mul_assoc] using hor.elim hboth.2 id)
      have e1 : (∃ h ∈ H, g * h ∈ c.side) ↔ g * h₀ ∈ c.side := ⟨fun ⟨h, hh, hm⟩ =>
        (hinv g h₀ h (huniq h hh (Or.inl hm))).1 hm, fun hm => ⟨h₀, hh₀, hm⟩⟩
      have e2 : (∃ h ∈ H, s * g * h ∈ c.side) ↔ s * (g * h₀) ∈ c.side := by
        refine ⟨fun ⟨h, hh, hm⟩ => ?_, fun hm => ⟨h₀, hh₀, by rwa [mul_assoc]⟩⟩
        have := (hinv (s * g) h₀ h (huniq h hh (Or.inr (by rwa [← mul_assoc])))).1 hm
        rwa [mul_assoc] at this
      rw [e1, e2]
      exact h0

end FarCut

end LowDimensionalTopology
