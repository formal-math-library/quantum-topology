/-
The relative Kauffman skein module of the cylinder: relative links may be taken coned near the
framed points, and coned links in one isotopy class are joined through coned links.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Blend
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.EndBlend
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.EndReparam
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Profile

/-!
# Coned links and isotopy classes

* `exists_isConedLink`, `exists_isConedMatched`: every relative link of the cylinder is isotopic
  to a coned one, and a link of rectangles to a coned link of rectangles with the same matching.
* `exists_eqvGen_conedStep`: two coned relative links with the same isotopy class are joined by a
  chain of families of relative links all coned to one positive depth.

The proof blends every parametrised link of a chain of isotopies with the cones over its ends,
with one profile and one depth for the whole chain (`BlendRelated`).
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## Families -/

/-- A parametrisation of a relative link is a constant family. -/
theorem isRelFamily_const {k n m : ℕ} {ξ : Fin k → ℝ → E3} {b : Fin n → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) :
    IsRelFamily ξ (fun _ => b) fun _ => a :=
  ⟨fun i => (h.1.1 i).contDiff.comp contDiff_snd,
    fun j => (h.2.2.1 j).contDiffOn.comp contDiff_snd.contDiffOn fun _ hq => hq.2, fun _ _ => h⟩

/-- The two ends of a family of relative links are isotopic. -/
theorem relIsotopic_of_isRelFamily {k n m : ℕ} {ξ : Fin k → ℝ → E3}
    {b : ℝ → Fin n → ℝ × ℝ → E3} {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (bandSet (b 0) ∪ arcSet (a 0))
      (bandSet (b 1) ∪ arcSet (a 1)) :=
  ⟨n, m, b, a, fun i => (h.1 i).contMDiff, fun j => (h.2.1 j).contMDiffOn, h.2.2, rfl, rfl⟩

/-- An isotopy of relative links is a family. -/
theorem exists_isRelFamily_of_relIsotopic {k : ℕ} {ξ : Fin k → ℝ → E3} {L L' : Set E3}
    (h : Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L L') :
    ∃ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → E3) (a : ℝ → Fin m → ℝ × ℝ → E3), IsRelFamily ξ b a ∧
      L = bandSet (b 0) ∪ arcSet (a 0) ∧ L' = bandSet (b 1) ∪ arcSet (a 1) := by
  obtain ⟨n, m, b, a, hb, ha, hp, h0, h1⟩ := h
  exact ⟨n, m, b, a, ⟨fun i => (hb i).contDiff, fun j => (ha j).contDiffOn, hp⟩, h0, h1⟩

/-- Rectangles that agree on the rectangle `[0, 1] × [-1, 1]` sweep out the same set. -/
theorem arcSet_congr {m : ℕ} {a a' : Fin m → ℝ × ℝ → E3}
    (h : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p = a' j p) : arcSet a = arcSet a' := by
  rw [arcSet_eq_iUnion_image, arcSet_eq_iUnion_image]
  exact iUnion_congr fun j => image_congr (h j)

/-- The blends of rectangles that agree on the rectangle `[0, 1] × [-1, 1]` agree there. -/
theorem endBlend_congr (χ : ℝ → ℝ) (ε τ : ℝ) {a a' : ℝ × ℝ → E3}
    (h : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a p = a' p) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : endBlend χ ε a τ p = endBlend χ ε a' τ p := by
  have h0 : a (0, p.2) = a' (0, p.2) := h _ ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
  have h1 : a (1, p.2) = a' (1, p.2) := h _ ⟨⟨zero_le_one, le_rfl⟩, hp.2⟩
  simp only [endBlend, h p hp, h0, h1]

/-- **The blend is an isotopy.**  If all stages of the blend of a parametrised relative link are
parametrisations of relative links, the link is isotopic to its blend. -/
theorem relIsotopic_endBlend {k n m : ℕ} {ξ : Fin k → ℝ → E3} {b : Fin n → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {ε : ℝ}
    (hE : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b fun j => endBlend χ ε (a j) τ) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (bandSet b ∪ arcSet a)
      (bandSet b ∪ arcSet fun j => endBlend χ ε (a j) 1) := by
  have hfam : IsRelFamily ξ (fun _ => b) fun τ j => endBlend χ ε (a j) τ :=
    ⟨(isRelFamily_const hp).1, fun j =>
      contDiffOn_endBlend hχ ε (a := fun _ => a j) ((isRelFamily_const hp).2.1 j) contDiff_fst, hE⟩
  have h0 : (fun j => endBlend χ ε (a j) 0) = a :=
    funext fun j => funext fun p => endBlend_zero χ ε (a j) p
  have := relIsotopic_of_isRelFamily hfam
  rwa [h0] at this

/-- **Every relative link is isotopic to a coned one.**  From `exists_isRelLinkParam_endBlend` for
the constant
family and `exists_isProfile`: the family `τ ↦ endBlend χ ε (a j) τ`. -/
theorem exists_isConedLink {k : ℕ} (ξ : Fin k → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) {L : Set E3}
    (hL : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L) :
    ∃ (ε : ℝ) (L' : Set E3), 0 < ε ∧ IsConedLink ξ ε L' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L L' := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  obtain ⟨δ, hδ, hE⟩ := exists_isRelLinkParam_endBlend ξ hξ hside _ _ (isRelFamily_const hp)
  obtain ⟨X, χ, hX, hχ⟩ := exists_isProfile hδ
  obtain ⟨ε₀, hε₀, hE'⟩ := hE X χ hχ
  have hX0 : 0 < X := by linarith
  have hε : 0 < min ε₀ (1 / (2 * X)) := lt_min hε₀ (by positivity)
  have hεX : min ε₀ (1 / (2 * X)) * X ≤ 1 / 2 := by
    calc min ε₀ (1 / (2 * X)) * X ≤ 1 / (2 * X) * X :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hX0.le
      _ = 1 / 2 := by field_simp
  have hE'' := fun τ hτ => hE' _ ⟨hε, min_le_left _ _⟩ τ hτ 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨_, _, hε, ⟨n, m, b, _, hE'' 1 ⟨zero_le_one, le_rfl⟩, isConed_endBlend hχ hε hεX a, rfl⟩,
    relIsotopic_endBlend hp hχ.contDiff hE''⟩

/-- The same for a link of rectangles, keeping the matching. -/
theorem exists_isConedMatched {n : ℕ} (ξ : Fin (2 * n) → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    {m : Equiv.Perm (Fin (2 * n))} {L : Set E3} (hL : IsMatched ξ m L) :
    ∃ (ε : ℝ) (L' : Set E3), 0 < ε ∧ IsConedMatched ξ ε m L' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L L' := by
  obtain ⟨a, hp, rfl, hm⟩ := hL
  obtain ⟨δ, hδ, hE⟩ := exists_isRelLinkParam_endBlend ξ hξ hside _ _ (isRelFamily_const hp)
  obtain ⟨X, χ, hX, hχ⟩ := exists_isProfile hδ
  obtain ⟨ε₀, hε₀, hE'⟩ := hE X χ hχ
  have hX0 : 0 < X := by linarith
  have hε : 0 < min ε₀ (1 / (2 * X)) := lt_min hε₀ (by positivity)
  have hεX : min ε₀ (1 / (2 * X)) * X ≤ 1 / 2 := by
    calc min ε₀ (1 / (2 * X)) * X ≤ 1 / (2 * X) * X :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hX0.le
      _ = 1 / 2 := by field_simp
  have hE'' := fun τ hτ => hE' _ ⟨hε, min_le_left _ _⟩ τ hτ 0 ⟨le_rfl, zero_le_one⟩
  have hband : bandSet (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → E3) = ∅ := by
    ext x
    simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact i.elim0
  have hiso := relIsotopic_endBlend hp hχ.contDiff hE''
  rw [hband, empty_union, empty_union] at hiso
  refine ⟨_, _, hε,
    ⟨_, hE'' 1 ⟨zero_le_one, le_rfl⟩, isConed_endBlend hχ hε hεX a, rfl, fun j => ?_⟩, hiso⟩
  obtain ⟨i, h0, h1⟩ := hm j
  exact ⟨i, by rw [endBlend_left hχ hε hεX, h0], by rw [endBlend_right hχ hε hεX, h1]⟩

/-! ## Blends of the links of a chain of isotopies -/

/-- Two parametrised relative links are *blend-related*: there is a rate such that for every
profile of this rate and every sufficiently small depth `ε` the blends of the two links are
joined by a chain of families of relative links coned to the depth `ε`. -/
def BlendRelated {k : ℕ} (ξ : Fin k → ℝ → E3) {n m n' m' : ℕ} (b : Fin n → ℝ × ℝ → E3)
    (a : Fin m → ℝ × ℝ → E3) (b' : Fin n' → ℝ × ℝ → E3) (a' : Fin m' → ℝ × ℝ → E3) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (X : ℝ) (χ : ℝ → ℝ), IsProfile δ₀ X χ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε ∈ Ioc (0 : ℝ) ε₀, Relation.EqvGen (ConedStep ξ ε)
      (bandSet b ∪ arcSet fun j => endBlend χ ε (a j) 1)
      (bandSet b' ∪ arcSet fun j => endBlend χ ε (a' j) 1)

/-- Being blend-related is symmetric. -/
theorem BlendRelated.symm {k : ℕ} {ξ : Fin k → ℝ → E3} {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} {b' : Fin n' → ℝ × ℝ → E3} {a' : Fin m' → ℝ × ℝ → E3}
    (h : BlendRelated ξ b a b' a') : BlendRelated ξ b' a' b a := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  refine ⟨δ₀, hδ₀, fun X χ hχ => ?_⟩
  obtain ⟨ε₀, hε₀, h'⟩ := h X χ hχ
  exact ⟨ε₀, hε₀, fun ε hε => Relation.EqvGen.symm _ _ (h' ε hε)⟩

/-- Being blend-related is transitive. -/
theorem BlendRelated.trans {k : ℕ} {ξ : Fin k → ℝ → E3} {n m n' m' n'' m'' : ℕ}
    {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3} {b' : Fin n' → ℝ × ℝ → E3}
    {a' : Fin m' → ℝ × ℝ → E3} {b'' : Fin n'' → ℝ × ℝ → E3} {a'' : Fin m'' → ℝ × ℝ → E3}
    (h : BlendRelated ξ b a b' a') (h' : BlendRelated ξ b' a' b'' a'') :
    BlendRelated ξ b a b'' a'' := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := h
  obtain ⟨δ₂, hδ₂, h₂⟩ := h'
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun X χ hχ => ?_⟩
  obtain ⟨ε₁, hε₁, h₁'⟩ := h₁ X χ (hχ.mono_rate (min_le_left _ _))
  obtain ⟨ε₂, hε₂, h₂'⟩ := h₂ X χ (hχ.mono_rate (min_le_right _ _))
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => Relation.EqvGen.trans _ _ _
    (h₁' ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩) (h₂' ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩)⟩

/-- **The two ends of a family are blend-related**: by `exists_isRelLinkParam_endBlend` the blends
of the members of the
family form a family of coned links. -/
theorem blendRelated_of_isRelFamily {k n m : ℕ} {ξ : Fin k → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    {b : ℝ → Fin n → ℝ × ℝ → E3} {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a) :
    BlendRelated ξ (b 0) (a 0) (b 1) (a 1) := by
  obtain ⟨δ, hδ, hE⟩ := exists_isRelLinkParam_endBlend ξ hξ hside b a h
  refine ⟨δ, hδ, fun X χ hχ => ?_⟩
  obtain ⟨ε₀, hε₀, hE'⟩ := hE X χ hχ
  have hX0 : 0 < X := by linarith [hχ.one_lt]
  refine ⟨min ε₀ (1 / (2 * X)), lt_min hε₀ (by positivity), fun ε hε => ?_⟩
  have hεX : ε * X ≤ 1 / 2 := by
    calc ε * X ≤ 1 / (2 * X) * X :=
          mul_le_mul_of_nonneg_right (hε.2.trans (min_le_right _ _)) hX0.le
      _ = 1 / 2 := by field_simp
  exact Relation.EqvGen.rel _ _ ⟨n, m, b, fun u j => endBlend χ ε (a u j) 1,
    ⟨h.1, fun j => contDiffOn_endBlend hχ.contDiff ε (a := fun u => a u j) (h.2.1 j)
        contDiff_const,
      fun u hu => hE' ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ 1 ⟨zero_le_one, le_rfl⟩ u hu⟩,
    fun u _ => isConed_endBlend hχ hε.1 hεX (a u), rfl, rfl⟩

/-- **Two parametrisations of one relative link are blend-related**: by `exists_reparam_family` the
first is joined
to a parametrisation with the end germs of the second, whose blend is the blend of the second. -/
theorem blendRelated_of_eq {k n m n' m' : ℕ} {ξ : Fin k → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3} {b' : Fin n' → ℝ × ℝ → E3}
    {a' : Fin m' → ℝ × ℝ → E3} (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a)
    (hp' : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b' a')
    (hset : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') : BlendRelated ξ b a b' a' := by
  obtain ⟨η, A, hη, -, hfam, himg, hA0, -, hg, hg'⟩ := exists_reparam_family ξ hξ hp hp'
    isOpen_univ (fun _ _ _ => mem_univ _) (by rw [inter_univ, inter_univ, hset]) (η₀ := 1) one_pos
  obtain ⟨δ₀, hδ₀, h⟩ := blendRelated_of_isRelFamily hξ hside hfam
  refine ⟨δ₀, hδ₀, fun X χ hχ => ?_⟩
  obtain ⟨ε₀, hε₀, h'⟩ := h X χ hχ
  have hX0 : 0 < X := by linarith [hχ.one_lt]
  refine ⟨min ε₀ (min (η / X) (1 / (2 * X))),
    lt_min hε₀ (lt_min (div_pos hη hX0) (by positivity)), fun ε hε => ?_⟩
  have hεη : ε * X ≤ η :=
    (le_div_iff₀ hX0).1 (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεX : ε * X ≤ 1 / 2 := by
    calc ε * X ≤ 1 / (2 * X) * X := mul_le_mul_of_nonneg_right
          (hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))) hX0.le
      _ = 1 / 2 := by field_simp
  have h1 : Relation.EqvGen (ConedStep ξ ε) (bandSet b ∪ arcSet fun j => endBlend χ ε (A 0 j) 1)
      (bandSet b ∪ arcSet fun j => endBlend χ ε (A 1 j) 1) :=
    h' ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have e0 : arcSet (fun j => endBlend χ ε (A 0 j) 1) = arcSet fun j => endBlend χ ε (a j) 1 :=
    arcSet_congr fun j p hp => endBlend_congr χ ε 1 (hA0 j) hp
  have e1 : bandSet b ∪ arcSet (fun j => endBlend χ ε (A 1 j) 1) =
      bandSet b' ∪ arcSet fun j => endBlend χ ε (a' j) 1 := by
    have hpA : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b (A 1) := hfam.2.2 1 ⟨zero_le_one, le_rfl⟩
    have hA1 : arcSet (A 1) = arcSet a := by
      rw [arcSet_eq_iUnion_image, arcSet_eq_iUnion_image]
      exact iUnion_congr fun j => himg 1 ⟨zero_le_one, le_rfl⟩ j
    have hg'' : ∀ j' e', ∃ j e, ∀ s ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm a' j' e' (s, t) = endGerm (A 1) j e (s, t) := fun j' e' => by
      obtain ⟨j, e, hje⟩ := hg' j' e'
      exact ⟨j, e, fun s hs t ht => (hje s hs t ht).symm⟩
    have hz : endZone (A 1) (ε * X) = endZone a' (ε * X) :=
      (endZone_subset_of_germs hεη hg).antisymm (endZone_subset_of_germs hεη hg'')
    have hbz : blendZone χ ε (A 1) (ε * X) = blendZone χ ε a' (ε * X) :=
      (blendZone_subset_of_germs χ ε hεη hg).antisymm (blendZone_subset_of_germs χ ε hεη hg'')
    rw [bandSet_union_arcSet_endBlend hχ hε.1 hεX hpA,
      bandSet_union_arcSet_endBlend hχ hε.1 hεX hp', hA1, hset, hz, hbz]
  rw [e0, e1] at h1
  exact h1

/-- **The links of a chain of isotopies are blend-related**, for all their parametrisations. -/
theorem blendRelated_of_eqvGen {k : ℕ} {ξ : Fin k → ℝ → E3} (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    {L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ}
    (h : Relation.EqvGen
      (fun L L' : Directed.RelLink 𝓘(ℝ, E3) cyl
        ξ => Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L.1 L'.1) L L') :
    ∀ {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
      {b' : Fin n' → ℝ × ℝ → E3} {a' : Fin m' → ℝ × ℝ → E3},
      IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a → IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b' a' →
      L.1 = bandSet b ∪ arcSet a → L'.1 = bandSet b' ∪ arcSet a' → BlendRelated ξ b a b' a' := by
  induction h with
  | rel x y hxy =>
    intro n m n' m' b a b' a' hp hp' hx hy
    obtain ⟨N, M, B, A, hfam, h0, h1⟩ := exists_isRelFamily_of_relIsotopic hxy
    exact ((blendRelated_of_eq hξ hside hp (hfam.2.2 0 ⟨le_rfl, zero_le_one⟩)
      (hx.symm.trans h0)).trans (blendRelated_of_isRelFamily hξ hside hfam)).trans
      (blendRelated_of_eq hξ hside (hfam.2.2 1 ⟨zero_le_one, le_rfl⟩) hp' (h1.symm.trans hy))
  | refl x =>
    intro n m n' m' b a b' a' hp hp' hx hy
    exact blendRelated_of_eq hξ hside hp hp' (hx.symm.trans hy)
  | symm x y _ ih =>
    intro n m n' m' b a b' a' hp hp' hx hy
    exact (ih hp' hp hy hx).symm
  | trans x y z _ _ ih₁ ih₂ =>
    intro n m n' m' b a b' a' hp hp' hx hz
    obtain ⟨N, M, B, A, hq, hy⟩ := y.2
    exact (ih₁ hp hq hx hy).trans (ih₂ hq hp' hy hz)

/-- **Coned links in one isotopy class are joined through coned links.**  If two coned
relative links have the same class, they are joined by a chain of families of relative links all
coned to one positive depth.  From `exists_isRelLinkParam_endBlend` for the families of the chain,
`exists_reparam_family` at the links of
the chain (two parametrisations of one link) and at its two ends, one profile and one `ε` for
all of them. -/
theorem exists_eqvGen_conedStep {k : ℕ} (ξ : Fin k → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    {L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hL : IsConedLink ξ ε₁ L.1) (hL' : IsConedLink ξ ε₂ L'.1)
    (h : (Quot.mk _ L : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) = Quot.mk _ L') :
    ∃ ε : ℝ, 0 < ε ∧ Relation.EqvGen (ConedStep ξ ε) L.1 L'.1 := by
  obtain ⟨n, m, b, a, hp, hc, hLe⟩ := hL
  obtain ⟨n', m', b', a', hp', hc', hLe'⟩ := hL'
  obtain ⟨δ₀, hδ₀, hB⟩ := blendRelated_of_eqvGen hξ hside
    ((Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eq.1 h)) hp hp' hLe hLe'
  obtain ⟨X, χ, hX, hχ⟩ := exists_isProfile hδ₀
  obtain ⟨ε₀, hε₀, hB'⟩ := hB X χ hχ
  have hX0 : 0 < X := by linarith
  have hε : 0 < min ε₀ (min (ε₁ / X) (ε₂ / X)) :=
    lt_min hε₀ (lt_min (div_pos hε₁ hX0) (div_pos hε₂ hX0))
  have h1 : min ε₀ (min (ε₁ / X) (ε₂ / X)) * X ≤ ε₁ :=
    (le_div_iff₀ hX0).1 ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : min ε₀ (min (ε₁ / X) (ε₂ / X)) * X ≤ ε₂ :=
    (le_div_iff₀ hX0).1 ((min_le_right _ _).trans (min_le_right _ _))
  have e1 : arcSet (fun j => endBlend χ (min ε₀ (min (ε₁ / X) (ε₂ / X))) (a j) 1) = arcSet a :=
    arcSet_congr fun j p hp => endBlend_of_isConed hχ hε h1 hc j 1 hp
  have e2 : arcSet (fun j => endBlend χ (min ε₀ (min (ε₁ / X) (ε₂ / X))) (a' j) 1) = arcSet a' :=
    arcSet_congr fun j p hp => endBlend_of_isConed hχ hε h2 hc' j 1 hp
  have := hB' _ ⟨hε, min_le_left _ _⟩
  rw [e1, e2, ← hLe, ← hLe'] at this
  exact ⟨_, hε, this⟩

end RelKauffmanCylinder

end Skein
