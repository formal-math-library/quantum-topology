/-
Heegaard splittings of the 3-sphere as homeomorphisms with two glued handlebodies.
-/
import Canon.WRT.HeegaardSplitting
import Canon.Lemmas.Manifold3.Handlebody

/-!
# The 3-sphere as two handlebodies glued along their boundaries

Two copies of the standard handlebody are glued by a homeomorphism `S` of the boundary surface.  A
Heegaard splitting with the gluing map `S` is a homeomorphism of the glued space with the 3-sphere,
together with a smooth collar on both sides of the image of the boundary surface.

## Main results

* `WRT.HeegaardSplitting.exists_eq_iff_exists_homeomorph`: the two forms agree.
-/

open Manifold3 Set Metric
open scoped Manifold ContDiff

namespace WRT.HeegaardSplitting

/-- Only matched points are the same after a gluing along a matching. -/
theorem quot_mk_eq_iff {α β : Type*} {p : α → Prop} {q : β → Prop}
    (S : {x : α // p x} ≃ {y : β // q y}) {a b : α ⊕ β} :
    Quot.mk (fun a b : α ⊕ β => ∃ x, a = .inl x.1 ∧ b = .inr (S x).1) a = Quot.mk _ b ↔
      a = b ∨ (∃ x, a = .inl x.1 ∧ b = .inr (S x).1) ∨ ∃ x, b = .inl x.1 ∧ a = .inr (S x).1 := by
  constructor
  · intro h
    replace h := Quot.eqvGen_exact h
    induction h with
    | rel _ _ h => exact .inr (.inl h)
    | refl => exact .inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm Or.symm
    | trans _ _ _ _ _ ih ih' =>
      obtain rfl | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ := ih
      · exact ih'
      · obtain rfl | ⟨y, hy, -⟩ | ⟨y, rfl, hy⟩ := ih'
        · exact .inr (.inl ⟨x, rfl, rfl⟩)
        · cases hy
        · rw [S.injective (Subtype.ext (Sum.inr.inj hy))]
          exact .inl rfl
      · obtain rfl | ⟨y, hy, rfl⟩ | ⟨y, rfl, hy⟩ := ih'
        · exact .inr (.inr ⟨x, rfl, rfl⟩)
        · rw [Subtype.ext (Sum.inl.inj hy)]
          exact .inl rfl
        · cases hy
  · rintro (rfl | h | h)
    exacts [rfl, Quot.sound h, (Quot.sound h).symm]

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}
  {S : {x : handlebody g // (x : ℂ × ℝ) ∈ frontier (handlebody g)} ≃ₜ
    {x : handlebody g // (x : ℂ × ℝ) ∈ frontier (handlebody g)}}
  {φ₁ φ₂ : handlebody g → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {c : F × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **A Heegaard splitting is a homeomorphism of the glued handlebodies with the sphere**, with a
smooth collar of the surface between them. -/
theorem exists_eq_iff_exists_homeomorph :
    (∃ s : HeegaardSplitting oF g, s.gluing = S ∧ s.fstEmbedding = φ₁ ∧ s.sndEmbedding = φ₂ ∧
      s.orientation = o ∧ s.bicollar = c) ↔
      (∃ e : Quot (fun a b : handlebody g ⊕ handlebody g =>
          ∃ x, a = .inl x.1 ∧ b = .inr (S x).1) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (∀ x, e (Quot.mk _ (.inl x)) = φ₁ x) ∧ ∀ x, e (Quot.mk _ (.inr x)) = φ₂ x) ∧
      IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧ c.Injective ∧
      (Skein.thickenedOrientation oF).Preserves o c ∧
      c '' (univ ×ˢ {0}) = φ₁ '' {x | (x : ℂ × ℝ) ∈ frontier (handlebody g)} ∧
      ∀ p t, (t ≤ 0 → c (p, t) ∈ range φ₁) ∧ (0 ≤ t → c (p, t) ∈ range φ₂) := by
  have : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  constructor
  · rintro ⟨s, rfl, rfl, rfl, rfl, rfl⟩
    have h₁ := s.range_fstEmbedding
    have h₂ := s.range_sndEmbedding
    have h₃ (v) : v ∈ range s.fstEmbedding ∨ v ∈ range s.sndEmbedding := by
      rw [← mem_union, s.range_union_range]
      trivial
    have h₀ : s.bicollar '' (univ ×ˢ {0}) = range s.fstEmbedding ∩ range s.sndEmbedding := by
      rw [s.image_zero, compl_union, h₁, h₂, inter_comm]
    have h₀' (p) : s.bicollar (p, 0) ∈ range s.fstEmbedding ∩ range s.sndEmbedding :=
      h₀ ▸ mem_image_of_mem _ (by simp)
    refine ⟨⟨(isHomeomorph_iff_continuous_bijective.2 ⟨continuous_quot_lift (f := Sum.elim
        s.fstEmbedding s.sndEmbedding) ?_ (s.isEmbedding_fstEmbedding.continuous.sumElim
          s.isEmbedding_sndEmbedding.continuous), ?_, ?_⟩).homeomorph, fun _ => rfl, fun _ => rfl⟩,
      s.isLocalDiffeomorph, s.injective, s.preserves, ?_, fun p t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · rintro _ _ ⟨x, rfl, rfl⟩
      exact (s.sndEmbedding_gluing x).symm
    · have key {x y} (h : s.fstEmbedding x = s.sndEmbedding y) : Quot.mk (fun a b :
          handlebody g ⊕ handlebody g => ∃ x, a = .inl x.1 ∧ b = .inr (s.gluing x).1) (.inl x) =
            Quot.mk _ (.inr y) :=
        have hx := (s.fstEmbedding_mem_range_iff x).1 ⟨y, h.symm⟩
        Quot.sound ⟨⟨x, hx⟩, rfl, congrArg Sum.inr (s.isEmbedding_sndEmbedding.injective
          (h.symm.trans (s.sndEmbedding_gluing ⟨x, hx⟩).symm))⟩
      rintro ⟨x | x⟩ ⟨y | y⟩ h
      · exact congrArg (Quot.mk _ ∘ Sum.inl) (s.isEmbedding_fstEmbedding.injective h)
      · exact key h
      · exact (key h.symm).symm
      · exact congrArg (Quot.mk _ ∘ Sum.inr) (s.isEmbedding_sndEmbedding.injective h)
    · intro y
      obtain ⟨x, hx⟩ | ⟨x, hx⟩ := h₃ y
      exacts [⟨Quot.mk _ (.inl x), hx⟩, ⟨Quot.mk _ (.inr x), hx⟩]
    · rw [h₀]
      ext y
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨x, (s.fstEmbedding_mem_range_iff x).1 hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_range_self x, (s.fstEmbedding_mem_range_iff x).2 hx⟩
    · obtain ht | rfl := ht.lt_or_eq
      · exact (h₃ _).resolve_right fun h => (h₂ ▸ h :) (s.mem_lower p t ht)
      · exact (h₀' p).1
    · obtain ht | rfl := ht.lt_or_eq
      · exact (h₃ _).resolve_left fun h => (h₁ ▸ h :) (s.mem_upper p t ht)
      · exact (h₀' p).2
  · rintro ⟨⟨e, h₁, h₂⟩, hl, hi, ho, h₀, hc⟩
    have hk (a) : e (Quot.mk _ a) = Sum.elim φ₁ φ₂ a := by
      rcases a
      exacts [h₁ _, h₂ _]
    have key (a b) : Sum.elim φ₁ φ₂ a = Sum.elim φ₁ φ₂ b ↔ a = b ∨
        (∃ x, a = .inl x.1 ∧ b = .inr (S x).1) ∨ ∃ x, b = .inl x.1 ∧ a = .inr (S x).1 := by
      rw [← hk, ← hk, e.injective.eq_iff]
      exact quot_mk_eq_iff S.toEquiv
    have hφ : Continuous (Sum.elim φ₁ φ₂) := by
      rw [← funext hk]
      exact e.continuous.comp continuous_quot_mk
    have hφ₁ : Topology.IsClosedEmbedding φ₁ := (hφ.comp continuous_inl).isClosedEmbedding
      fun x y h => by simpa using (key (.inl x) (.inl y)).1 h
    have hφ₂ : Topology.IsClosedEmbedding φ₂ := (hφ.comp continuous_inr).isClosedEmbedding
      fun x y h => by simpa using (key (.inr x) (.inr y)).1 h
    have hS (x) : φ₂ (S x) = φ₁ x := (key (.inr (S x).1) (.inl x.1)).2 (.inr (.inr ⟨x, rfl, rfl⟩))
    have hS' {x y} (h : φ₁ x = φ₂ y) : ∃ z, x = z.1 ∧ y = (S z).1 := by
      simpa using (key (.inl x) (.inr y)).1 h
    have hm₁ (x) : φ₁ x ∈ range φ₂ ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g) := by
      refine ⟨fun ⟨y, hy⟩ => ?_, fun hx => ⟨S ⟨x, hx⟩, hS _⟩⟩
      obtain ⟨z, rfl, -⟩ := hS' hy.symm
      exact z.2
    have hm₂ (x) : φ₂ x ∈ range φ₁ ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g) := by
      refine ⟨fun ⟨y, hy⟩ => ?_, fun hx => ⟨S.symm ⟨x, hx⟩, by rw [← hS, S.apply_symm_apply]⟩⟩
      obtain ⟨z, -, rfl⟩ := hS' hy
      exact (S z).2
    have h₃ : range φ₁ ∩ range φ₂ = c '' (univ ×ˢ {0}) := by
      rw [h₀]
      ext y
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨x, (hm₁ x).1 hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_range_self x, (hm₁ x).2 hx⟩
    have h₄ (p t) (h : c (p, t) ∈ range φ₁ ∩ range φ₂) : t = 0 := by
      obtain ⟨⟨q, t'⟩, ⟨-, rfl⟩, hq⟩ := h₃ ▸ h
      exact (Prod.mk.inj (hi hq)).2.symm
    exact ⟨{
      gluing := S
      fstEmbedding := φ₁
      sndEmbedding := φ₂
      isEmbedding_fstEmbedding := hφ₁.isEmbedding
      isEmbedding_sndEmbedding := hφ₂.isEmbedding
      range_union_range := by
        rw [← Sum.elim_range, ← funext hk]
        exact (e.surjective.comp Quot.mk_surjective).range_eq
      fstEmbedding_mem_range_iff := hm₁
      sndEmbedding_mem_range_iff := hm₂
      sndEmbedding_gluing := hS
      lower := ⟨(range φ₂)ᶜ, hφ₂.isClosed_range.isOpen_compl⟩
      upper := ⟨(range φ₁)ᶜ, hφ₁.isClosed_range.isOpen_compl⟩
      range_fstEmbedding := (compl_compl _).symm
      range_sndEmbedding := (compl_compl _).symm
      orientation := o
      bicollar := c
      isLocalDiffeomorph := hl
      injective := hi
      preserves := ho
      image_zero := by
        rw [← h₃, inter_comm]
        simp
      mem_lower p t ht h := ht.ne (h₄ p t ⟨(hc p t).1 ht.le, h⟩)
      mem_upper p t ht h := ht.ne' (h₄ p t ⟨h, (hc p t).2 ht.le⟩) }, rfl, rfl, rfl, rfl, rfl⟩

end WRT.HeegaardSplitting
