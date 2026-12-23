/-
General position of collared parametrised relative framed links over a surface.
-/
import Canon.Lemmas.Skein.Fibred.GermPosition
import Canon.Lemmas.Skein.RelFibred.Span.GoodParam
import Canon.Lemmas.Skein.RelFibred.ThinClean
import Canon.Lemmas.Skein.Relative.AmbientFix

/-!
# General position of collared relative links

Let `p : W → F` be smoothly fibred with a section `s` over a surface with boundary and let the
framed points be in standard position.  Finitely many parametrised relative framed links whose
rectangles are collared are brought into general position all at once by the end of one smooth
family of diffeomorphisms of `W` which starts at the identity, has compact support in the
interior and fixes every point over the zone of the collars: the collars stay, the links stay
clean, and the thin germs of the moved links (`Skein.RelFibred.thinGerm`) are regular.

The closed theorem `Skein.Fibred.exists_diffeomorph_family_isRegularGerm` is applied to the thin
germs, which are regular over a neighbourhood of the zone from the start
(`Skein.RelFibred.exists_thin_clean`).

## Main results

* `Skein.RelFibred.exists_forall_sizes_diffeomorph_family_isRegularGerm_thinGerm`: general
  position of finitely many collared parametrised relative links, for any small sizes and
  widths of the thin germs, chosen for each link, at which the thin germs are regular near a
  closed set of the surface which is to stay fixed.
* `Skein.RelFibred.exists_forall_diffeomorph_family_isRegularGerm_thinGerm_of_isRegularGermOver`:
  the same for one size `δ` and one width, fixing the points over the zone of size `2 * δ`.
* `Skein.RelFibred.exists_forall_diffeomorph_family_isRegularGerm_thinGerm`: general position
  of finitely many collared parametrised relative links for all small sizes and widths of the
  thin germs, chosen for each link.
* `Skein.RelFibred.exists_diffeomorph_family_isRegularGerm_thinGerm_of_isClosed`: general
  position of finitely many collared parametrised relative links, fixing moreover the points
  over a closed set of the surface near which the thin germs are regular already.
* `Skein.RelFibred.exists_diffeomorph_family_isRegularGerm_thinGerm`: general position of
  finitely many collared parametrised relative links.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

/-- Finitely many positive numbers have a positive lower bound below a given positive
number. -/
theorem exists_pos_le_le_of_finite {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ j, 0 < f j) {c : ℝ}
    (hc : 0 < c) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ c ∧ ∀ j, δ ≤ f j := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨c, hc, le_rfl, fun j => (hι.false j).elim⟩
  · obtain ⟨j₀, hj₀⟩ := Finite.exists_min f
    exact ⟨min c (f j₀), lt_min hc (hf j₀), min_le_left _ _, fun j =>
      (min_le_right _ _).trans (hj₀ j)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

omit [TopologicalSpace W] [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W]
  [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The system of the images of the closed germs and the rectangles under a map is the image of
their system. -/
theorem relGerm_comp_left {n m : ℕ} (f : W → W) (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) (x : Fin (n + m)) (q : ℝ × ℝ) :
    relGerm (fun i q => f (b i q)) (fun j q => f (a j q)) x q = f (relGerm b a x q) := by
  induction x using Fin.addCases with
  | left i => simp
  | right j => simp

omit [TopologicalSpace W] [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W]
  [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The thin germ of the images of the closed germs and the rectangles under a map is the image
of their thin germ. -/
theorem thinGerm_comp_left {n m : ℕ} (f : W → W) (δ w : ℝ) (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) :
    thinGerm δ w (fun i q => f (b i q)) (fun j q => f (a j q)) =
      fun x q => f (thinGerm δ w b a x q) := by
  funext x q
  induction x using Fin.addCases with
  | left i => simp
  | right j => simp

/-- **General position of collared relative links, for chosen sizes.**  Let `p : W → F` be
smoothly fibred with a section `s`, let the framed points `ξ` be in standard position, and let
`(b j, a j)` be finitely many parametrisations of relative framed links whose rectangles are
collared of size `δ₀`.  Let moreover `Q₀` be a closed set of the surface with an open
neighbourhood `W₀`.  Then there are a size `δ₁` and a width `w₁` such that for all sizes
`δ j ≤ δ₁` and widths `w j ≤ w₁`, `w j ≤ δ j / 4`, for which the thin germs are regular over
`W₀`, there is a smooth family `Ψ v` of diffeomorphisms of `W`, starting at the identity, fixing
every point over the zone of size `δ₁` and over `Q₀`, and every point outside a compact set of
interior points, such that for every `j` the images of the bands under `Ψ 1` parametrise a
relative framed link, are collared and clean of every size up to `δ₁`, and their thin germ of
size `δ j` and width `w j` is regular.  The diffeomorphisms can be taken so small that they map
given compact sets `K k` into given open sets `U k` containing them. -/
theorem exists_forall_sizes_diffeomorph_family_isRegularGerm_thinGerm
    (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    {ι : Type*} [Finite ι] {n m : ι → ℕ} {b : ∀ j, Fin (n j) → ℝ × ℝ → W}
    {a : ∀ j, Fin (m j) → ℝ × ℝ → W} {δ₀ : ℝ} (h : ∀ j, IsRelLinkParam I univ ξ (b j) (a j))
    (hcol : ∀ j, IsCollared s χ δ₀ (a j)) {Q₀ W₀ : Set F} (hQ₀ : IsClosed Q₀)
    (hW₀ : IsOpen W₀) (hQW₀ : Q₀ ⊆ W₀)
    {κ : Type*} [Finite κ] {K U : κ → Set W} (hK : ∀ k, IsCompact (K k))
    (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) :
    ∃ δ₁ w₁ : ℝ, 0 < δ₁ ∧ 0 < w₁ ∧ ∀ δ w : ι → ℝ, (∀ j, δ j ∈ Ioc 0 δ₁) →
      (∀ j, w j ∈ Ioc 0 w₁) → (∀ j, w j ≤ δ j / 4) →
      (∀ j, IsRegularGermOver o p (thinGerm (δ j) (w j) (b j) (a j)) W₀) →
      ∃ Ψ : ℝ → W ≃ₘ⟮I, I⟯ W,
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
        (∀ v x, p x ∈ zone χ δ₁ ∪ Q₀ → Ψ v x = x) ∧
        (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Ψ v '' K k ⊆ U k) ∧
        (∃ C : Set W, IsCompact C ∧ (∀ x ∈ C, I.IsInteriorPoint x) ∧
          ∀ v x, Ψ v x ≠ x → x ∈ C) ∧
        ∀ j, IsRelLinkParam I univ ξ (fun i q => Ψ 1 (b j i q)) (fun i q => Ψ 1 (a j i q)) ∧
          (∀ δ' ∈ Ioc 0 δ₁, IsCollared s χ δ' (fun i q => Ψ 1 (a j i q)) ∧
            IsClean p s χ δ' (fun i q => Ψ 1 (b j i q)) (fun i q => Ψ 1 (a j i q))) ∧
          IsRegularGerm o p
            (thinGerm (δ j) (w j) (fun i q => Ψ 1 (b j i q)) fun i q => Ψ 1 (a j i q)) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- sizes which serve all the links
  choose δ' w' Ω hδ' hδ'' hw' hΩ hzΩ hclean hthin using fun j =>
    exists_thin_clean hps o hst (h j).isRelFamily_const fun _ _ => hcol j
  obtain ⟨δ₁, hδ₁, hδ₁1, hδj⟩ := exists_pos_le_le_of_finite hδ' one_pos
  obtain ⟨w₁, hw₁, -, hwj⟩ := exists_pos_le_le_of_finite hw' one_pos
  refine ⟨δ₁, w₁, hδ₁, hw₁, fun δ w hδ hw hwδ hregW₀ => ?_⟩
  have hδle : ∀ j : ι, δ₁ ≤ δ₀ := fun j => (hδj j).trans (hδ'' j).le
  have hδhalf : ∀ j : ι, δ j < 1 / 2 := fun j =>
    ((hδ j).2.trans (hδle j)).trans_lt (hcol j).2.1
  have hreg : ∀ j, IsRegularGermOver o p (thinGerm (δ j) (w j) (b j) (a j))
      ((⋂ j, Ω j) ∪ W₀) := fun j =>
    (((hthin j (δ j) ⟨(hδ j).1, (hδ j).2.trans (hδj j)⟩ (w j)
      ⟨(hw j).1, (hw j).2.trans (hwj j)⟩ (hwδ j)).2.2 (fun _ _ => 0) fun _ _ => h01).mono
        (iInter_subset _ j)).union (hregW₀ j)
  obtain ⟨Ψ, hΨ, hΨ0, hΨQ, hΨK, hΨreg, C, hC, hCint, hCsupp⟩ :=
    exists_diffeomorph_family_isRegularGerm hp
      (g := fun j => thinGerm (δ j) (w j) (b j) (a j))
      (fun j => isBandGerm_thinGerm (h j) (hδ j).1 (hδhalf j) (hw j).1 (hwδ j))
      ((isClosed_zone hst hδ₁1).union hQ₀) ((isOpen_iInter_of_finite hΩ).union hW₀)
      (union_subset_union (subset_iInter fun j => (zone_mono χ (hδj j)).trans (hzΩ j)) hQW₀)
      hreg hK hU hKU
  have hΨZ : ∀ v x, p x ∈ zone χ δ₁ → Ψ v x = x := fun v x hx => hΨQ v x (Or.inl hx)
  -- the diffeomorphisms fix the boundary
  have hfix : ∀ x ∈ Cᶜ, Ψ 1 x = x := fun x hx => by
    by_contra hne
    exact hx (hCsupp 1 x hne)
  have hbd : I.boundary W ⊆ Cᶜ := fun x hx hxC =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hCint x hxC) hx
  -- no point moves into the zone
  have hback : ∀ y, p (Ψ 1 y) ∈ zone χ δ₁ → Ψ 1 y = y := fun y hy =>
    (Ψ 1).injective (hΨZ 1 _ hy)
  refine ⟨Ψ, hΨ, hΨ0, hΨQ, hΨK, ⟨C, hC, hCint, hCsupp⟩, fun j =>
    ⟨(h j).comp_of_fixing (Ψ 1) hfix (by simp) hbd, fun ζ hζ =>
      ⟨⟨hζ.1, (hζ.2.trans (hδle j)).trans_lt (hcol j).2.1, fun i => ?_⟩,
        fun x σ hσ hx => ?_⟩, ?_⟩⟩
  · -- the collars do not move
    obtain ⟨i₁, i₁', hii⟩ := (hcol j).2.2 i
    refine ⟨i₁, i₁', fun σ hσ t ht => ?_⟩
    obtain ⟨e1, e2⟩ := hii σ ⟨hσ.1, hσ.2.trans (hζ.2.trans (hδle j))⟩ t ht
    constructor
    · change Ψ 1 (a j i (σ, t)) = _
      rw [e1]
      refine hΨZ 1 _ (zone_mono χ hζ.2 ?_)
      rw [proj_collarBand hps.proj_section]
      exact symm_halfPoint_mem_zone i₁ hσ.1 hσ.2 (by rw [abs_neg]; exact abs_le.2 ht)
    · change Ψ 1 (a j i (1 - σ, t)) = _
      rw [e2]
      refine hΨZ 1 _ (zone_mono χ hζ.2 ?_)
      rw [proj_collarBand hps.proj_section]
      exact symm_halfPoint_mem_zone i₁' hσ.1 hσ.2 (abs_le.2 ht)
  · -- the links stay clean
    rw [relGerm_comp_left] at hx ⊢
    have e := hback _ (zone_mono χ hζ.2 hx)
    rw [e] at hx ⊢
    exact hclean j ζ ⟨hζ.1, hζ.2.trans (hδj j)⟩ 0 h01 x σ hσ hx
  · rw [thinGerm_comp_left]
    exact hΨreg j

/-- **General position of collared relative links, for all small sizes.**  Let `p : W → F` be
smoothly fibred with a section `s`, let the framed points `ξ` be in standard position, and let
`(b j, a j)` be finitely many parametrisations of relative framed links whose rectangles are
collared of size `δ₀`.  Let moreover `Q₀` be a closed set of the surface with an open
neighbourhood `W₀` over which the thin germs of all small sizes and widths are regular.  Then
there is a size `δ₁ ≤ δ₀` such that for all sizes `δ j ≤ δ₁` there is a width `w₁` such that for
all widths `w j ≤ w₁`, `w j ≤ δ j / 4`, there is a smooth family `Ψ v` of diffeomorphisms of `W`,
starting at the identity, fixing every point over the zone of size `δ₁` and over `Q₀`, and every
point outside a compact set of interior points, such that for every `j` the images of the bands
under `Ψ 1` parametrise a relative framed link, are collared of size `δ₁` and clean over the
zone of size `δ₁`, and their thin germ of size `δ j` and width `w j` is regular.  The
diffeomorphisms can be taken so small that they map given compact sets `K k` into given open
sets `U k` containing them. -/
theorem exists_forall_diffeomorph_family_isRegularGerm_thinGerm (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {ι : Type*} [Finite ι]
    {n m : ι → ℕ} {b : ∀ j, Fin (n j) → ℝ × ℝ → W} {a : ∀ j, Fin (m j) → ℝ × ℝ → W} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (h : ∀ j, IsRelLinkParam I univ ξ (b j) (a j))
    (hcol : ∀ j, IsCollared s χ δ₀ (a j)) {Q₀ W₀ : Set F} (hQ₀ : IsClosed Q₀)
    (hW₀ : IsOpen W₀) (hQW₀ : Q₀ ⊆ W₀)
    (hreg₀ : ∀ δ ∈ Ioc 0 δ₀, ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w ∈ Ioc 0 w₀, w ≤ δ / 4 →
      ∀ j, IsRegularGermOver o p (thinGerm δ w (b j) (a j)) W₀)
    {κ : Type*} [Finite κ] {K U : κ → Set W} (hK : ∀ k, IsCompact (K k))
    (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ ∀ δ : ι → ℝ, (∀ j, δ j ∈ Ioc 0 δ₁) →
      ∃ w₁ : ℝ, 0 < w₁ ∧ ∀ w : ι → ℝ, (∀ j, w j ∈ Ioc 0 w₁) → (∀ j, w j ≤ δ j / 4) →
      ∃ Ψ : ℝ → W ≃ₘ⟮I, I⟯ W,
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
        (∀ v x, p x ∈ zone χ δ₁ ∪ Q₀ → Ψ v x = x) ∧
        (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Ψ v '' K k ⊆ U k) ∧
        (∃ C : Set W, IsCompact C ∧ (∀ x ∈ C, I.IsInteriorPoint x) ∧
          ∀ v x, Ψ v x ≠ x → x ∈ C) ∧
        ∀ j, IsRelLinkParam I univ ξ (fun i q => Ψ 1 (b j i q)) (fun i q => Ψ 1 (a j i q)) ∧
          IsCollared s χ δ₁ (fun i q => Ψ 1 (a j i q)) ∧
          IsClean p s χ δ₁ (fun i q => Ψ 1 (b j i q)) (fun i q => Ψ 1 (a j i q)) ∧
          IsRegularGerm o p
            (thinGerm (δ j) (w j) (fun i q => Ψ 1 (b j i q)) fun i q => Ψ 1 (a j i q)) := by
  obtain ⟨δ₂, w₂, hδ₂, hw₂, hall⟩ :=
    exists_forall_sizes_diffeomorph_family_isRegularGerm_thinGerm hp hps hst h hcol hQ₀ hW₀
      hQW₀ hK hU hKU
  have hmem : min δ₂ δ₀ ∈ Ioc 0 δ₂ := ⟨lt_min hδ₂ hδ₀, min_le_left _ _⟩
  refine ⟨min δ₂ δ₀, hmem.1, min_le_right _ _, fun δ hδ => ?_⟩
  choose w₀ hw₀ hregW₀ using fun j =>
    hreg₀ (δ j) ⟨(hδ j).1, (hδ j).2.trans (min_le_right _ _)⟩
  obtain ⟨w₁, hw₁, hw₁₂, hw₁j⟩ := exists_pos_le_le_of_finite hw₀ hw₂
  refine ⟨w₁, hw₁, fun w hw hwδ => ?_⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨQ, hΨK, hC, hj⟩ := hall δ w
    (fun j => ⟨(hδ j).1, (hδ j).2.trans (min_le_left _ _)⟩)
    (fun j => ⟨(hw j).1, (hw j).2.trans hw₁₂⟩) hwδ
    fun j => hregW₀ j (w j) ⟨(hw j).1, (hw j).2.trans (hw₁j j)⟩ (hwδ j) j
  exact ⟨Ψ, hΨ, hΨ0, fun v x hx => hΨQ v x (hx.imp (fun hz => zone_mono χ hmem.2 hz) id), hΨK,
    hC, fun j => ⟨(hj j).1, ((hj j).2.1 _ hmem).1, ((hj j).2.1 _ hmem).2, (hj j).2.2⟩⟩

/-- **General position of collared relative links, fixing the zone of twice the size.**  Let
`p : W → F` be smoothly fibred with a section `s`, let the framed points `ξ` be in standard
position, and let `(b j, a j)` be finitely many parametrisations of relative framed links whose
rectangles are collared of size `δ₀`.  Let moreover `Q₀` be a closed set of the surface with an
open neighbourhood `W₀`.  Then there are a size `δ₁` and a width `w₁` such that for every size
`δ ≤ δ₁` and width `w ≤ w₁`, `w ≤ δ / 4`, for which the thin germs are regular over `W₀`, there
is a smooth family `Ψ v` of diffeomorphisms of `W`, starting at the identity and fixing every
point over the zone of size `2 * δ` and over `Q₀`, such that for every `j` the images of the
bands under `Ψ 1` parametrise a relative framed link, are collared of size `δ` and clean over
the zone of size `δ`, and their thin germ of size `δ` and width `w` is regular. -/
theorem exists_forall_diffeomorph_family_isRegularGerm_thinGerm_of_isRegularGermOver
    (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    {ι : Type*} [Finite ι] {n m : ι → ℕ} {b : ∀ j, Fin (n j) → ℝ × ℝ → W}
    {a : ∀ j, Fin (m j) → ℝ × ℝ → W} {δ₀ : ℝ} (h : ∀ j, IsRelLinkParam I univ ξ (b j) (a j))
    (hcol : ∀ j, IsCollared s χ δ₀ (a j)) {Q₀ W₀ : Set F} (hQ₀ : IsClosed Q₀)
    (hW₀ : IsOpen W₀) (hQW₀ : Q₀ ⊆ W₀) :
    ∃ δ₁ w₁ : ℝ, 0 < δ₁ ∧ 0 < w₁ ∧ ∀ δ ∈ Ioc 0 δ₁, ∀ w ∈ Ioc 0 w₁, w ≤ δ / 4 →
      (∀ j, IsRegularGermOver o p (thinGerm δ w (b j) (a j)) W₀) →
      ∃ Ψ : ℝ → W ≃ₘ⟮I, I⟯ W, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => Ψ q.1 q.2) ∧
        (∀ x, Ψ 0 x = x) ∧ (∀ v x, p x ∈ zone χ (2 * δ) ∪ Q₀ → Ψ v x = x) ∧
        ∀ j, IsRelLinkParam I univ ξ (fun i q => Ψ 1 (b j i q)) (fun i q => Ψ 1 (a j i q)) ∧
          IsCollared s χ δ (fun i q => Ψ 1 (a j i q)) ∧
          IsClean p s χ δ (fun i q => Ψ 1 (b j i q)) (fun i q => Ψ 1 (a j i q)) ∧
          IsRegularGerm o p
            (thinGerm δ w (fun i q => Ψ 1 (b j i q)) fun i q => Ψ 1 (a j i q)) := by
  obtain ⟨δ₂, w₂, hδ₂, hw₂, hall⟩ :=
    exists_forall_sizes_diffeomorph_family_isRegularGerm_thinGerm hp hps hst h hcol hQ₀ hW₀
      hQW₀ (κ := Empty) (K := fun k => k.elim) (U := fun k => k.elim) (fun k => k.elim)
      (fun k => k.elim) fun k => k.elim
  refine ⟨δ₂ / 2, w₂, by linarith, hw₂, fun δ hδ w hw hwδ hreg => ?_⟩
  have hmem : δ ∈ Ioc 0 δ₂ := ⟨hδ.1, by linarith [hδ.2]⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨQ, -, -, hj⟩ := hall (fun _ => δ) (fun _ => w) (fun _ => hmem)
    (fun _ => hw) (fun _ => hwδ) hreg
  exact ⟨Ψ, hΨ, hΨ0,
    fun v x hx => hΨQ v x (hx.imp (fun hz => zone_mono χ (by linarith [hδ.2]) hz) id),
    fun j => ⟨(hj j).1, ((hj j).2.1 _ hmem).1, ((hj j).2.1 _ hmem).2, (hj j).2.2⟩⟩

/-- **General position of collared relative links, relative form.**  Let `p : W → F` be smoothly
fibred with a section `s`, let the framed points `ξ` be in standard position, and let `(b j, a j)`
be finitely many parametrisations of relative framed links whose rectangles are collared of size
`δ₀`.  Let moreover `Q₀` be a closed set of the surface with an open neighbourhood `W₀` over which
the thin germs of all small sizes and widths are regular.  Then there are a size `δ ≤ δ₀`, a width
`w ≤ δ / 4` and a smooth family `Ψ v` of diffeomorphisms of `W`, starting at the identity, fixing
every point over the zone of size `δ` and over `Q₀`, and every point outside a compact set of
interior points, such that for every `j` the images of the bands under `Ψ 1` parametrise a
relative framed link, are collared of size `δ` and clean over the zone of size `δ`, and their
thin germ of size `δ` and width `w` is regular.  The diffeomorphisms can be taken so small that
they map given compact sets `K k` into given open sets `U k` containing them. -/
theorem exists_diffeomorph_family_isRegularGerm_thinGerm_of_isClosed (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {ι : Type*} [Finite ι]
    {n m : ι → ℕ} {b : ∀ j, Fin (n j) → ℝ × ℝ → W} {a : ∀ j, Fin (m j) → ℝ × ℝ → W} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (h : ∀ j, IsRelLinkParam I univ ξ (b j) (a j))
    (hcol : ∀ j, IsCollared s χ δ₀ (a j)) {Q₀ W₀ : Set F} (hQ₀ : IsClosed Q₀)
    (hW₀ : IsOpen W₀) (hQW₀ : Q₀ ⊆ W₀)
    (hreg₀ : ∀ δ ∈ Ioc 0 δ₀, ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w ∈ Ioc 0 w₀, w ≤ δ / 4 →
      ∀ j, IsRegularGermOver o p (thinGerm δ w (b j) (a j)) W₀)
    {κ : Type*} [Finite κ] {K U : κ → Set W} (hK : ∀ k, IsCompact (K k))
    (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) :
    ∃ (δ w : ℝ) (Ψ : ℝ → W ≃ₘ⟮I, I⟯ W), 0 < δ ∧ δ ≤ δ₀ ∧ 0 < w ∧ w ≤ δ / 4 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ v x, p x ∈ zone χ δ ∪ Q₀ → Ψ v x = x) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Ψ v '' K k ⊆ U k) ∧
      (∃ C : Set W, IsCompact C ∧ (∀ x ∈ C, I.IsInteriorPoint x) ∧ ∀ v x, Ψ v x ≠ x → x ∈ C) ∧
      ∀ j, IsRelLinkParam I univ ξ (fun i q => Ψ 1 (b j i q)) (fun i q => Ψ 1 (a j i q)) ∧
        IsCollared s χ δ (fun i q => Ψ 1 (a j i q)) ∧
        IsClean p s χ δ (fun i q => Ψ 1 (b j i q)) (fun i q => Ψ 1 (a j i q)) ∧
        IsRegularGerm o p
          (thinGerm δ w (fun i q => Ψ 1 (b j i q)) fun i q => Ψ 1 (a j i q)) := by
  obtain ⟨δ, hδ, hδle, hall⟩ := exists_forall_diffeomorph_family_isRegularGerm_thinGerm hp hps
    hst hδ₀ h hcol hQ₀ hW₀ hQW₀ hreg₀ hK hU hKU
  obtain ⟨w₁, hw₁, hall⟩ := hall (fun _ => δ) fun _ => ⟨hδ, le_rfl⟩
  have hw : 0 < min w₁ (δ / 4) := lt_min hw₁ (by linarith)
  obtain ⟨Ψ, hΨ⟩ := hall (fun _ => min w₁ (δ / 4)) (fun _ => ⟨hw, min_le_left _ _⟩)
    fun _ => min_le_right _ _
  exact ⟨δ, min w₁ (δ / 4), Ψ, hδ, hδle, hw, min_le_right _ _, hΨ⟩

/-- **General position of collared relative links.**  Let `p : W → F` be smoothly fibred with a
section `s`, let the framed points `ξ` be in standard position, and let `(b j, a j)` be finitely
many parametrisations of relative framed links whose rectangles are collared of size `δ₀`.  Then
there are a size `δ ≤ δ₀`, a width `w ≤ δ / 4` and a smooth family `Ψ v` of diffeomorphisms of
`W`, starting at the identity, fixing every point over the zone of size `δ` and every point
outside a compact set of interior points, such that for every `j` the images of the bands under
`Ψ 1` parametrise a relative framed link, are collared of size `δ` and clean over the zone of
size `δ`, and their thin germ of size `δ` and width `w` is regular. -/
theorem exists_diffeomorph_family_isRegularGerm_thinGerm (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {ι : Type*} [Finite ι]
    {n m : ι → ℕ} {b : ∀ j, Fin (n j) → ℝ × ℝ → W} {a : ∀ j, Fin (m j) → ℝ × ℝ → W} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (h : ∀ j, IsRelLinkParam I univ ξ (b j) (a j))
    (hcol : ∀ j, IsCollared s χ δ₀ (a j)) :
    ∃ (δ w : ℝ) (Ψ : ℝ → W ≃ₘ⟮I, I⟯ W), 0 < δ ∧ δ ≤ δ₀ ∧ 0 < w ∧ w ≤ δ / 4 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ v x, p x ∈ zone χ δ → Ψ v x = x) ∧
      (∃ C : Set W, IsCompact C ∧ (∀ x ∈ C, I.IsInteriorPoint x) ∧ ∀ v x, Ψ v x ≠ x → x ∈ C) ∧
      ∀ j, IsRelLinkParam I univ ξ (fun i q => Ψ 1 (b j i q)) (fun i q => Ψ 1 (a j i q)) ∧
        IsCollared s χ δ (fun i q => Ψ 1 (a j i q)) ∧
        IsClean p s χ δ (fun i q => Ψ 1 (b j i q)) (fun i q => Ψ 1 (a j i q)) ∧
        IsRegularGerm o p
          (thinGerm δ w (fun i q => Ψ 1 (b j i q)) fun i q => Ψ 1 (a j i q)) := by
  obtain ⟨δ, w, Ψ, hδ, hδle, hw, hwle, hΨ, hΨ0, hΨQ, -, hC, hj⟩ :=
    exists_diffeomorph_family_isRegularGerm_thinGerm_of_isClosed hp hps hst hδ₀ h hcol
      (Q₀ := ∅) (W₀ := ∅) isClosed_empty isOpen_empty le_rfl
      (fun δ _ => ⟨1, one_pos, fun w _ _ j => isRegularGermOver_empty o p _⟩) (κ := Empty)
      (K := fun k => k.elim) (U := fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
      fun k => k.elim
  exact ⟨δ, w, Ψ, hδ, hδle, hw, hwle, hΨ, hΨ0, fun v x hx => hΨQ v x (Or.inl hx), hC, hj⟩

end Skein.RelFibred
