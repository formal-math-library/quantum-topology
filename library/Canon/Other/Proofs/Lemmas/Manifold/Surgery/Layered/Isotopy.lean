import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic

/-!
# Isotopies of layered links

Smooth families of bands at levels which keep the cores apart give isotopic framed links. So a
word may be changed by a family of bands, in particular by carrying one band along an isotopy of
the surface.

## Main results

* `LayerCollar.isIsotopicVia_of_bands`: families of bands at levels give isotopic links;
* `LayerCollar.equivalent_of_families`, `LayerCollar.equivalent_of_family`: families of words;
* `LayerCollar.equivalent_map_of_isotopic`: a band and its image under a map isotopic to the
  identity give equivalent words.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Signed bands with the same band and the same sign are equal. -/
@[ext]
theorem SignedBand.ext {b b' : SignedBand F} (h : b.band = b'.band) (hs : b.sign = b'.sign) :
    b = b' := by
  cases b; cases b'; cases h; cases hs; rfl

namespace LayerCollar

variable (c : LayerCollar F)

/-- A smooth family of bands at smoothly varying levels is a smooth family of thickened bands. -/
theorem contDiff_thickBand_family {B : ℝ → SignedBand F} {z : ℝ → ℝ}
    (hB : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ fun p : ℝ × (ℝ × ℝ) => (B p.1).band p.2)
    (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun q : ℝ × ((ℝ × ℝ) × ℝ) => c.thickBand (B q.1) (z q.1) q.2 :=
  contMDiff_iff_contDiff.1 (c.isLocalDiffeomorph.contMDiff.comp
    ((hB.comp (contDiff_fst.contMDiff.prodMk (contDiff_fst.comp contDiff_snd).contMDiff)).prodMk
      ((hz.comp contDiff_fst).add (contDiff_snd.comp contDiff_snd)).contMDiff))

/-- The cores of smooth families of bands, at levels that keep them apart, and their turns are a
smooth family of framed links, whose ends are isotopic. -/
theorem isIsotopicVia_of_bands {L L' : SpatialFramedLink}
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (B : Fin L.numComponents → ℝ → SignedBand F) (z : Fin L.numComponents → ℝ → ℝ)
    (hB : ∀ i, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞
      fun p : ℝ × (ℝ × ℝ) => (B i p.1).band p.2)
    (hsign : ∀ i u, (B i u).sign = (B i 0).sign) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hsep : ∀ u i j s t, i ≠ j → z i u = z j u → (B i u).band (s, 0) ≠ (B j u).band (t, 0))
    (h0 : ∀ i, L.curve i = fun t => c.thickBand (B i 0) (z i 0) ((t, 0), 0))
    (hW0 : ∀ i, L.framing i =
      fun t => fderiv ℝ (c.thickBand (B i 0) (z i 0)) ((t, 0), 0) (turn (B i 0).sign t))
    (h1 : ∀ i, L'.curve (e i) = fun t => c.thickBand (B i 1) (z i 1) ((t, 0), 0))
    (hW1 : ∀ i, L'.framing (e i) =
      fun t => fderiv ℝ (c.thickBand (B i 1) (z i 1)) ((t, 0), 0) (turn (B i 1).sign t)) :
    L.IsIsotopicVia L' e := by
  have hG := fun i => c.contDiff_thickBand_family (hB i) (hz i)
  refine SpatialFramedLink.isIsotopicVia_of_family e
    (H := fun i u t => c.thickBand (B i u) (z i u) ((t, 0), 0))
    (W := fun i u t => fderiv ℝ (c.thickBand (B i u) (z i u)) ((t, 0), 0) (turn (B i u).sign t))
    (fun i => (hG i).comp (contDiff_fst.prodMk
      ((contDiff_snd.prodMk contDiff_const).prodMk contDiff_const)))
    (fun i => ?_) (fun i u => c.periodic_thickBand (B i u) (z i u))
    (fun i u => c.deriv_thickBand_ne_zero (B i u) (z i u)) (fun u i j s t h => ?_)
    (fun i u => c.isFraming_turn (B i u) (z i u)) (fun i => (h0 i).symm) (fun i => (hW0 i).symm)
    (fun i => (h1 i).symm) (fun i => (hW1 i).symm)
  · simp only [hsign i]
    refine ContDiff.clm_apply ?_ ?_
    · exact ContDiff.fderiv (f := fun (p : ℝ × ℝ) q => c.thickBand (B i p.1) (z i p.1) q)
        (g := fun p : ℝ × ℝ => ((p.2, (0 : ℝ)), (0 : ℝ))) (m := ∞) (n := ∞)
        ((hG i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
        ((contDiff_snd.prodMk contDiff_const).prodMk contDiff_const) (by simp)
    · exact (contDiff_const.prodMk (contDiff_const.mul contDiff_snd).cos).prodMk
        (contDiff_const.mul (contDiff_const.mul contDiff_snd).sin)
  · obtain ⟨hp, hl⟩ := Prod.ext_iff.1 (c.injective h)
    simp only [add_zero] at hl
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, ((B i u).isAnnularBand.injective_mod _ _ hp).2⟩
    · exact absurd hp (hsep u i j s t hij hl)

/-- Words with isotopic layered links are equivalent. -/
theorem equivalent_of_isIsotopicVia {v w : List (SignedBand F)}
    {e : Fin (c.layeredLink v).numComponents ≃ Fin (c.layeredLink w).numComponents}
    (h : (c.layeredLink v).IsIsotopicVia (c.layeredLink w) e) : c.Equivalent v w :=
  .rel _ _ (.inl (SpatialFramedLink.IsIsotopic.isIsotopicUnoriented ⟨e, h⟩))

/-- The ends of a smooth family of words are equivalent. -/
theorem equivalent_of_families (W : List (ℝ → SignedBand F))
    (hW : ∀ B ∈ W,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ fun p : ℝ × (ℝ × ℝ) => (B p.1).band p.2)
    (hsign : ∀ B ∈ W, ∀ u, (B u).sign = (B 0).sign) :
    c.Equivalent (W.map (· 0)) (W.map (· 1)) := by
  refine c.equivalent_of_isIsotopicVia (e := finCongr (by simp [layeredLink]))
    (c.isIsotopicVia_of_bands _
      (fun i : Fin (W.map fun B : ℝ →
        SignedBand F => B 0).length => W[(i : ℕ)]'(by simpa using i.isLt))
      (fun i _ => ((i : ℕ) : ℝ))
      (fun i => hW _ (List.getElem_mem _)) (fun i => hsign _ (List.getElem_mem _))
      (fun _ => contDiff_const) (fun u i j s t hij h => absurd (Fin.ext (Nat.cast_injective h)) hij)
      (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => ?_)
  all_goals simp [layeredLink, List.getElem_map] <;> rfl

/-- A band may be moved along a smooth family of bands. -/
theorem equivalent_of_family (u v : List (SignedBand F)) {B : ℝ → SignedBand F}
    (hB : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ fun p : ℝ × (ℝ × ℝ) => (B p.1).band p.2)
    (hsign : ∀ r, (B r).sign = (B 0).sign) :
    c.Equivalent (u ++ B 0 :: v) (u ++ B 1 :: v) := by
  have hc : ∀ b : SignedBand F,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ fun p : ℝ × (ℝ × ℝ) => b.band p.2 :=
    fun b => b.isAnnularBand.contMDiff.comp contMDiff_snd
  have h := c.equivalent_of_families
    (u.map (fun b _ => b) ++ B :: v.map (fun b _ => b)) (fun A hA => ?_) (fun A hA => ?_)
  · simpa [List.map_map, Function.comp_def] using h
  all_goals
    simp only [List.mem_append, List.mem_map, List.mem_cons] at hA
    rcases hA with ⟨b, -, rfl⟩ | rfl | ⟨b, -, rfl⟩
  · exact hc b
  · exact hB
  · exact hc b
  · exact fun _ => rfl
  · exact hsign
  · exact fun _ => rfl

/-- A band and its image under a map isotopic to the identity give equivalent words. -/
theorem equivalent_map_of_isotopic (u v : List (SignedBand F)) (b : SignedBand F)
    {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hφ : IsCompactlyIsotopicToId (𝓡 2) φ) :
    c.Equivalent (u ++ b :: v) (u ++ b.map φ :: v) := by
  obtain ⟨Φ, hΦ, -, h0, h1, -⟩ := hφ
  have h := c.equivalent_of_family u v (B := fun r => b.map (Φ r))
    (hΦ.comp (contMDiff_fst.prodMk (b.isAnnularBand.contMDiff.comp contMDiff_snd)))
    (fun _ => rfl)
  rwa [show b.map (Φ 0) = b from SignedBand.ext (funext fun q => h0 _) rfl,
    show b.map (Φ 1) = b.map φ from SignedBand.ext (funext fun q => congrFun h1 (b.band q)) rfl]
    at h

end LayerCollar

end Canon
