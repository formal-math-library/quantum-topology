/-
Isotopies of bands of a framed link made of several pieces, each moved by its own family of maps.
-/
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.StackIsotopy

/-!
# Moving the pieces of a framed link

A framed link of `N` is often the union of the images of framed links `L₁`, `L₂`, … of other
manifolds `M₁`, `M₂`, … under maps into `N`.  If each piece is moved by its own smooth
one-parameter family of maps, each an embedding along its link, and the images stay pairwise
disjoint, the union moves by an isotopy of bands.  The manifolds `M₁`, `M₂`, … may have different
models, so the pieces cannot be put together into one manifold first.

## Main definitions

* `Skein.IsBandDeformation J G`: the one-parameter family `G` of families of maps is jointly
  smooth and is a family of bands at every time in `[0, 1]`.
* `Skein.IsMovingPiece J I F A`: the maps `F u : M → N` depend smoothly on `u` and, at every
  time in `[0, 1]`, are injective on `A` with injective differential at the points of `A`,
  which they send to interior points.

## Main statements

* `Skein.IsMovingPiece.isBandDeformation`: a moving piece carries a family of bands sweeping out
  `A` to a deformation of bands.
* `Skein.IsBandDeformation.append`: two deformations with disjoint band sets form a deformation.
* `Skein.IsBandDeformation.bandIsotopic`, `Skein.IsBandDeformation.bandIsotopic_opens`: a
  deformation joins the framed links at its two ends by an isotopy of bands, also inside an open
  subset containing all its bands.
* `Skein.FramedLink.exists_isBandDeformation_single`,
  `Skein.FramedLink.exists_isBandDeformation_pair`,
  `Skein.FramedLink.exists_isBandDeformation_triple`: one, two or three moving pieces with
  pairwise disjoint images sweep out a deformation of bands.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

variable (J) in
/-- A deformation of bands: a one-parameter family of families of maps `G u i : ℝ × ℝ → N` which
is jointly smooth in the parameter and the point, and is a family of bands at every time `u` in
`[0, 1]`. -/
def IsBandDeformation {n : ℕ} (G : ℝ → Fin n → ℝ × ℝ → N) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily J (G u)

/-- Two deformations of bands whose band sets are disjoint at every time in `[0, 1]` form a
deformation of bands. -/
theorem IsBandDeformation.append {n n' : ℕ} {G : ℝ → Fin n → ℝ × ℝ → N}
    {G' : ℝ → Fin n' → ℝ × ℝ → N} (hG : IsBandDeformation J G) (hG' : IsBandDeformation J G')
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (bandSet (G u)) (bandSet (G' u))) :
    IsBandDeformation J fun u => Fin.append (G u) (G' u) :=
  ⟨fun i => contMDiff_append_family hG.1 hG'.1 i,
    fun u hu => (hG.2 u hu).append (hG'.2 u hu) (hd u hu)⟩

/-- A deformation of bands joins the framed links it sweeps out at the times `0` and `1` by an
isotopy of bands. -/
theorem IsBandDeformation.bandIsotopic {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → N}
    (hG : IsBandDeformation J G) {K₀ K₁ : FramedLink J N} (h0 : (K₀ : Set N) = bandSet (G 0))
    (h1 : (K₁ : Set N) = bandSet (G 1)) : K₀.BandIsotopic K₁ :=
  ⟨n, G, hG.1, hG.2, h0, h1⟩

/-- A deformation of bands all of whose maps take their values in an open subset `U` joins the
framed links of `U` whose images it sweeps out at the times `0` and `1` by an isotopy of bands
of `U`. -/
theorem IsBandDeformation.bandIsotopic_opens {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → N}
    (hG : IsBandDeformation J G) {U : TopologicalSpace.Opens N} (hU : ∀ u i p, G u i p ∈ U)
    {K₀ K₁ : FramedLink J U} (h0 : Subtype.val '' (K₀ : Set U) = bandSet (G 0))
    (h1 : Subtype.val '' (K₁ : Set U) = bandSet (G 1)) : K₀.BandIsotopic K₁ :=
  FramedLink.bandIsotopic_of_forall_mem_opens hG.1 hG.2 hU h0 h1

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {H₃ : Type*}
  [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃} {M₃ : Type*} [TopologicalSpace M₃]
  [ChartedSpace H₃ M₃]

variable (J I₁) in
/-- A moving piece: the maps `F u : M₁ → N` depend smoothly on the parameter `u`, jointly with
the point, and at every time `u` in `[0, 1]` the map `F u` is injective on the set `A`, has
injective differential at the points of `A` and sends them to interior points of `N`. -/
def IsMovingPiece (F : ℝ → M₁ → N) (A : Set M₁) : Prop :=
  (ContMDiff (𝓘(ℝ, ℝ).prod I₁) J ∞ fun p : ℝ × M₁ => F p.1 p.2) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, InjOn (F u) A) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, Function.Injective (mfderiv I₁ J (F u) x)) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, J.IsInteriorPoint (F u x)

/-- A moving piece carries a family of bands sweeping out `A` to a deformation of bands. -/
theorem IsMovingPiece.isBandDeformation {F : ℝ → M₁ → N} {A : Set M₁}
    (hF : IsMovingPiece J I₁ F A) {n : ℕ} {b : Fin n → ℝ × ℝ → M₁} (hb : IsBandFamily I₁ b)
    (hA : A = bandSet b) : IsBandDeformation J fun u i p => F u (b i p) := by
  obtain ⟨hsm, hinj, hd, hint⟩ := hF
  subst hA
  have hFu : ∀ u : ℝ, ContMDiff I₁ J ∞ (F u) := fun u =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun i => ?_, fun u hu => hb.comp_of_injOn (hFu u) (hinj u hu) (hd u hu) (hint u hu)⟩
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod I₁) ∞
      (fun p : ℝ × ℝ × ℝ => (p.1, b i p.2)) :=
    contDiff_fst.contMDiff.prodMk ((hb.1 i).comp contDiff_snd.contMDiff)
  exact hsm.comp h2

omit [TopologicalSpace N] [TopologicalSpace M₁] in
/-- The band set of the deformation of a moving piece at time `u` is the image of the piece. -/
theorem bandSet_movingPiece (F : ℝ → M₁ → N) {n : ℕ} (b : Fin n → ℝ × ℝ → M₁) (u : ℝ) :
    bandSet (fun i p => F u (b i p)) = F u '' bandSet b :=
  bandSet_comp (F u) b

namespace FramedLink

/-- Two moving pieces whose images are disjoint at every time in `[0, 1]` sweep out a deformation
of bands: there is a deformation whose band set at every time `u` is the union of the images of
the two links under the maps at time `u`. -/
theorem exists_isBandDeformation_pair {L₁ : FramedLink I₁ M₁} {L₂ : FramedLink I₂ M₂}
    {F₁ : ℝ → M₁ → N} {F₂ : ℝ → M₂ → N} (h₁ : IsMovingPiece J I₁ F₁ (L₁ : Set M₁))
    (h₂ : IsMovingPiece J I₂ F₂ (L₂ : Set M₂))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (F₁ u '' (L₁ : Set M₁)) (F₂ u '' (L₂ : Set M₂))) :
    ∃ (n : ℕ) (G : ℝ → Fin n → ℝ × ℝ → N), IsBandDeformation J G ∧
      (∀ u, bandSet (G u) = F₁ u '' (L₁ : Set M₁) ∪ F₂ u '' (L₂ : Set M₂)) ∧
      ∀ u i p, G u i p ∈ range (F₁ u) ∪ range (F₂ u) := by
  obtain ⟨n₁, b₁, hb₁, hL₁⟩ := L₁.exists_bands
  obtain ⟨n₂, b₂, hb₂, hL₂⟩ := L₂.exists_bands
  have hL₁' : (L₁ : Set M₁) = bandSet b₁ := hL₁
  have hL₂' : (L₂ : Set M₂) = bandSet b₂ := hL₂
  have hG₁ := h₁.isBandDeformation hb₁ hL₁'
  have hG₂ := h₂.isBandDeformation hb₂ hL₂'
  refine ⟨n₁ + n₂, _, hG₁.append hG₂ fun u hu => ?_, fun u => ?_, fun u i p => ?_⟩
  · rw [bandSet_movingPiece, bandSet_movingPiece, ← hL₁', ← hL₂']
    exact hd u hu
  · rw [bandSet_append, bandSet_movingPiece, bandSet_movingPiece, ← hL₁', ← hL₂']
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact Or.inl ⟨_, rfl⟩
    | right j =>
      rw [Fin.append_right]
      exact Or.inr ⟨_, rfl⟩

/-- Three moving pieces whose images are pairwise disjoint at every time in `[0, 1]` sweep out a
deformation of bands. -/
theorem exists_isBandDeformation_triple {L₁ : FramedLink I₁ M₁} {L₂ : FramedLink I₂ M₂}
    {L₃ : FramedLink I₃ M₃} {F₁ : ℝ → M₁ → N} {F₂ : ℝ → M₂ → N} {F₃ : ℝ → M₃ → N}
    (h₁ : IsMovingPiece J I₁ F₁ (L₁ : Set M₁)) (h₂ : IsMovingPiece J I₂ F₂ (L₂ : Set M₂))
    (h₃ : IsMovingPiece J I₃ F₃ (L₃ : Set M₃))
    (hd₁₂ : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (F₁ u '' (L₁ : Set M₁)) (F₂ u '' (L₂ : Set M₂)))
    (hd₁₃ : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (F₁ u '' (L₁ : Set M₁)) (F₃ u '' (L₃ : Set M₃)))
    (hd₂₃ : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (F₂ u '' (L₂ : Set M₂)) (F₃ u '' (L₃ : Set M₃))) :
    ∃ (n : ℕ) (G : ℝ → Fin n → ℝ × ℝ → N), IsBandDeformation J G ∧
      (∀ u, bandSet (G u) =
        F₁ u '' (L₁ : Set M₁) ∪ F₂ u '' (L₂ : Set M₂) ∪ F₃ u '' (L₃ : Set M₃)) ∧
      ∀ u i p, G u i p ∈ range (F₁ u) ∪ range (F₂ u) ∪ range (F₃ u) := by
  obtain ⟨n, G, hG, hset, hmem⟩ := exists_isBandDeformation_pair h₁ h₂ hd₁₂
  obtain ⟨n₃, b₃, hb₃, hL₃⟩ := L₃.exists_bands
  have hL₃' : (L₃ : Set M₃) = bandSet b₃ := hL₃
  have hG₃ := h₃.isBandDeformation hb₃ hL₃'
  refine ⟨n + n₃, _, hG.append hG₃ fun u hu => ?_, fun u => ?_, fun u i p => ?_⟩
  · rw [hset, bandSet_movingPiece, ← hL₃']
    exact Disjoint.union_left (hd₁₃ u hu) (hd₂₃ u hu)
  · rw [bandSet_append, hset, bandSet_movingPiece, ← hL₃']
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact Or.inl (hmem u i p)
    | right j =>
      rw [Fin.append_right]
      exact Or.inr ⟨_, rfl⟩

/-- A single moving piece gives a deformation of bands sweeping out the image of the link. -/
theorem exists_isBandDeformation_single {L₁ : FramedLink I₁ M₁} {F₁ : ℝ → M₁ → N}
    (h₁ : IsMovingPiece J I₁ F₁ (L₁ : Set M₁)) :
    ∃ (n : ℕ) (G : ℝ → Fin n → ℝ × ℝ → N), IsBandDeformation J G ∧
      (∀ u, bandSet (G u) = F₁ u '' (L₁ : Set M₁)) ∧ ∀ u i p, G u i p ∈ range (F₁ u) := by
  obtain ⟨n₁, b₁, hb₁, hL₁⟩ := L₁.exists_bands
  have hL₁' : (L₁ : Set M₁) = bandSet b₁ := hL₁
  refine ⟨n₁, _, h₁.isBandDeformation hb₁ hL₁', fun u => ?_, fun u i p => ⟨_, rfl⟩⟩
  rw [bandSet_movingPiece, ← hL₁']

end FramedLink

end Skein
