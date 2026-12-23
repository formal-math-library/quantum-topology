/-
Plane A2 webs with upright ends.
-/
import Canon.Lemmas.Jordan.UprightEnd
import Canon.Lemmas.Skein.Spider.A2.StarWeb

/-!
# Plane A2 webs with upright ends

A plane A2 web in the lower half plane, cut into legs, becomes vertical near the real axis by a
homeomorphism of the plane that fixes the upper half plane.

## Main results

* `Skein.A2.IsStarWeb.exists_upright`
-/

open Set

namespace Skein.A2.IsStarWeb

variable {Λ : Type*} {s : List ℤˣ} {a : Λ → Set ℂ} {c f : Λ → ℂ} {σ : Λ → ℤˣ}

/-- A homeomorphism that fixes the upper half plane keeps the lower one. -/
theorem im_neg_of_fix {φ : ℂ ≃ₜ ℂ} (hφ : ∀ z, 0 ≤ z.im → φ z = z) {z : ℂ} (hz : z.im < 0) :
    (φ z).im < 0 := by
  by_contra h
  rw [φ.injective (hφ (φ z) (not_lt.1 h))] at h
  exact h hz

/-- A homeomorphism that fixes the upper half plane moves the lower one to itself. -/
theorem im_neg_iff_of_fix {φ : ℂ ≃ₜ ℂ} (hφ : ∀ z, 0 ≤ z.im → φ z = z) {z : ℂ} :
    (φ z).im < 0 ↔ z.im < 0 := by
  refine ⟨fun h => ?_, im_neg_of_fix hφ⟩
  by_contra! h'
  exact (hφ z h' ▸ h).not_ge h'

/-- A plane web is moved by a homeomorphism that fixes the upper half plane. -/
theorem map (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ) {φ : ℂ ≃ₜ ℂ}
    (hφ : ∀ z, 0 ≤ z.im → φ z = z) :
    IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s (fun l => φ '' a l) (φ ∘ c) (φ ∘ f) σ :=
  h.image φ.continuous.continuousOn φ.injective.injOn (fun _ hz => im_neg_of_fix hφ hz)
    fun k _ => hφ k (by simp)

/-- The foot of a leg lies in the lower half plane or on the real axis. -/
theorem foot_im (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ) (l : Λ) :
    (f l).im < 0 ∨ (f l).im = 0 := by
  rcases h.foot l with h | ⟨k, hk, -⟩
  · exact Or.inl h.1
  · exact Or.inr (by simp [hk])

/-- A plane web lies in the closed lower half plane. -/
theorem im_nonpos (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ) {l : Λ} {z : ℂ}
    (hz : z ∈ a l) : z.im ≤ 0 := by
  by_cases hzf : z = f l
  · exact hzf ▸ (h.foot_im l).elim le_of_lt le_of_eq
  · exact le_of_lt (h.inner l z hz hzf)

/-- An end of the web on the real axis belongs to one leg only. -/
theorem notMem_of_ne (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ) {l m : Λ}
    (hl : (f l).im = 0) (hlm : m ≠ l) : f l ∉ a m := fun hm => by
  rcases h.inter l m hlm.symm _ (h.isArc l).right_mem hm with e | e
  · exact h.centre_ne l l e.1.symm
  · rcases h.foot l with h' | ⟨k, -, -, h'⟩
    · exact (show (f l).im < 0 from h'.1).ne hl
    · exact hlm (h' m e.2.symm)

/-- The centres of a web with upright ends lie below the upright part. -/
theorem centre_im_lt (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ)
    {η : ℝ} {n : Λ} (hup : ∀ m, c m = c n → ∀ z ∈ a m, -η ≤ z.im → z.re = (f m).re ∧ (f m).im = 0) :
    (c n).im < -η := by
  by_contra! hη
  obtain ⟨m, hmn, hm⟩ : ∃ m, m ≠ n ∧ c m = c n := by
    rcases h.centre n with ⟨m, h1, h2, -⟩ | ⟨m, -, h1, -, -, h2, -⟩ <;> exact ⟨m, h1, h2⟩
  obtain ⟨h1, h2⟩ := hup n rfl _ (h.isArc n).left_mem hη
  obtain ⟨h3, h4⟩ := hup m hm _ (hm ▸ (h.isArc m).left_mem) hη
  have h5 : f m = f n := Complex.ext (h3.symm.trans h1) (h4.trans h2.symm)
  exact h.notMem_of_ne h2 hmn (h5 ▸ (h.isArc m).right_mem)

/-- **Upright ends.** The legs of a plane web become vertical near the real axis by a homeomorphism
which fixes the upper half plane and a given closed set that does not contain their ends on the
axis. -/
theorem exists_upright [Finite Λ] (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ)
    {B : Set ℂ} (hB : IsClosed B) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → φ z = z) ∧ (∀ z ∈ B, φ z = z) ∧ ∃ η > 0, ∀ l,
      ((f l).im = 0 → f l ∉ B) →
      ∀ z ∈ φ '' a l, -η ≤ z.im → z.re = (f l).re ∧ (f l).im = 0 := by
  classical
  have := Fintype.ofFinite Λ
  have key : ∀ T : Finset Λ, ∃ φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → φ z = z) ∧ (∀ z ∈ B, φ z = z) ∧
      ∀ l ∈ T, f l ∉ B → (f l).im = 0 →
      ∃ η > 0, ∀ z ∈ φ '' a l, -η ≤ z.im → z.re = (f l).re := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl ℂ, fun _ _ => rfl, fun _ _ => rfl,
        fun l hl => absurd hl (by simp)⟩
    | insert l T hl ih =>
      obtain ⟨φ, hφ, hφB, hT⟩ := ih
      by_cases hfl : f l ∉ B ∧ (f l).im = 0
      swap
      · refine ⟨φ, hφ, hφB, fun m hm hfB hfm => ?_⟩
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact absurd ⟨hfB, hfm⟩ hfl
        · exact hT m hm hfB hfm
      obtain ⟨hfB, hfl⟩ := hfl
      have h' := h.map hφ
      have hfl' : φ (f l) = f l := hφ _ hfl.ge
      obtain ⟨ψ, hψ, hψB, η, hη, hψη⟩ := Jordan.exists_homeomorph_upright (h'.isArc l)
        (k := φ (f l)) (by rw [hfl']; exact hfl) (fun z hz hzf => h'.inner l z hz hzf)
        (B := B ∪ ⋃ m ∈ (Finset.univ.erase l : Finset Λ), φ '' a m)
        (hB.union (isClosed_biUnion_finset fun m _ => (h'.isArc m).isClosed)) (by
          rw [hfl', mem_union, not_or]
          simp only [mem_iUnion, not_exists]
          exact ⟨hfB, fun m hm => hfl' ▸ h'.notMem_of_ne (l := l) (by simpa [hfl'] using hfl)
            (Finset.ne_of_mem_erase hm)⟩)
      refine ⟨φ.trans ψ, fun z hz => by rw [Homeomorph.trans_apply, hφ z hz, hψ z hz],
        fun z hz => by rw [Homeomorph.trans_apply, hφB z hz, hψB z (Or.inl hz)],
        fun m hm hmB hfm => ?_⟩
      have himg : φ.trans ψ '' a m = ψ '' (φ '' a m) := (image_image ψ φ (a m)).symm
      rw [himg]
      by_cases hml : m = l
      · subst hml
        rw [hfl'] at hψη
        exact ⟨η, hη, hψη⟩
      · rw [image_congr fun z hz => hψB z (Or.inr (mem_biUnion (Finset.mem_erase.2
          ⟨hml, Finset.mem_univ m⟩) hz)), image_id']
        exact hT m ((Finset.mem_insert.1 hm).resolve_left hml) hmB hfm
  obtain ⟨φ, hφ, hφB, hT⟩ := key Finset.univ
  have hall : ∀ l, ∃ η > 0, ((f l).im = 0 → f l ∉ B) → ∀ z ∈ φ '' a l, -η ≤ z.im →
      z.re = (f l).re ∧ (f l).im = 0 := by
    intro l
    rcases h.foot_im l with hfl | hfl
    · have h' := h.map hφ
      obtain ⟨w, hw, hmax⟩ := (h'.isArc l).isCompact.exists_isMaxOn ⟨_, (h'.isArc l).left_mem⟩
        Complex.continuous_im.continuousOn
      have hwneg : w.im < 0 := by
        by_cases hwf : w = φ (f l)
        · exact hwf ▸ im_neg_of_fix hφ hfl
        · exact h'.inner l w hw hwf
      refine ⟨-w.im / 2, by linarith, fun _ z hz hz' => ?_⟩
      have : z.im ≤ w.im := hmax hz
      linarith
    · by_cases hfB : f l ∈ B
      · exact ⟨1, one_pos, fun h => absurd hfB (h hfl)⟩
      · obtain ⟨η, hη, hz⟩ := hT l (Finset.mem_univ l) hfB hfl
        exact ⟨η, hη, fun _ z hz' hz'' => ⟨hz z hz' hz'', hfl⟩⟩
  choose η hη hz using hall
  rcases isEmpty_or_nonempty Λ with he | he
  · exact ⟨φ, hφ, hφB, 1, one_pos, fun l => isEmptyElim l⟩
  obtain ⟨l₀, hl₀⟩ := Finite.exists_min η
  exact ⟨φ, hφ, hφB, η l₀, hη l₀, fun l hB z hz' hz'' => hz l hB z hz' (by linarith [hl₀ l])⟩

end Skein.A2.IsStarWeb
