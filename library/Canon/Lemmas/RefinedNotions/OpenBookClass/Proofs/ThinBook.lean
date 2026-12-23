/-
Circles on the surface of a book made of thin arcs and their mirror images.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.DoubledArcs
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinArcs
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DoubledCircles

/-!
# Thin circles on the surface of a book

The thin arcs over the tunnels of a book make disjoint circles with their mirror images.  The
circles bound discs of the tunnels and leave the band of the meridian.

## Main results

* `RefinedNotions.OpenBookClass.exists_circles_of_isLegData`: the circles.
-/

open Set Function Topology Manifold3 FloerAnalysis HeegaardFloer
open FloerAnalysis.Surgery hiding endHeight
open FarFloer.LensSpace
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- **Thin arcs make circles on the surface of a book** with their mirror images. -/
theorem exists_circles_of_isLegData (hF : B.IsFrame F) {δ : ℝ} {σ : ℝ × ℝ → ℝ}
    (hT : IsTubeFrame (backTube B.tube) B.tunnel B.inclusion F B.place δ σ) {R : ℝ}
    {a : Fin B.number × Bool → ℝ → ℝ} {g : Fin B.number → ℝ → ℝ}
    (ha : ∀ (k : Fin B.number × Bool) x,
      B.strip k.1 (x, endHeight k.2) = rimPoint B.tube (a k x, 0))
    (hD : IsLegData (B.place + δ / 32) (15 / 32 * δ) R a g) :
    ∃ (c : Fin B.number → Circle → B.Surface) (γ : Fin B.number → ℝ → B.Surface),
      (∀ j, IsEmbedding (c j)) ∧ (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (∀ j, Bridge.BoundsSingularDisc (tunnelBody (backTube B.tube) B.tunnel)
        (B.inclusion '' range (c j))) ∧
      (∀ j, Disjoint (range (c j)) (range F.long)) ∧
      (∀ j s, ∀ t ∈ Icc (-(1 / 32) : ℝ) (7 / 8), F.band F.μ (s, t) ∉ range (c j)) ∧
      (∀ j, range (c j) ∩ range (F.lower (Fin.last B.number)) ⊆
        (fun t => F.band F.μ (0, t)) '' Ioo (-(1 / 2)) (-(1 / 32))) ∧
      (∀ j, ∀ t ∈ Icc (-3 : ℝ) 3, B.inclusion (γ j t) =
        thinArc B.tube B.turn B.strip (B.place + δ / 32) (15 / 32 * δ) R a g j t) ∧
      ∀ j p, p ∈ range (c j) ↔ p ∈ γ j '' Icc (-3) 3 ∨
        ∃ t ∈ Icc (-3 : ℝ) 3, B.inclusion p = mirror ρ B.turn (B.inclusion (γ j t)) := by
  have := X.t2Space
  have h := B.isPageTunnels
  have hfeet := notMem_feet_of_abs_le hT
  obtain ⟨b, hb⟩ : ∃ b, b = B.place + δ / 32 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = 15 / 32 * δ := ⟨_, rfl⟩
  rw [← hb, ← hη] at hD
  simp only [← hb, ← hη] at hfeet ⊢
  have h3 : ∀ x ∈ Icc (-1 : ℝ) 1, 3 * x ∈ Icc (-3 : ℝ) 3 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hang := fun j => pageAngle_thinArc h ha hD hfeet j
  obtain ⟨e, he, hed, hfr, hdisc, hmem⟩ := exists_doubledFamily h
    (γ := fun j x => thinArc B.tube B.turn B.strip b η R a g j (3 * x))
    (fun j => (continuousOn_thinArc h ha hD hfeet j).comp (by fun_prop) h3)
    (fun i j x hx y hy e => by
      obtain ⟨h1, h2⟩ := thinArc_injective h ha hD hfeet (h3 x hx) (h3 y hy) e
      exact ⟨h1, by linarith⟩)
    (fun j x hx => thinArc_mem_frontier h ha hD hfeet j (h3 x hx))
    (fun j x hx => (hang j).1 _ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun j x hx => (hang j).2 _ (by rw [abs_mul, hx]; norm_num)
  have hmem' : ∀ j x, x ∈ range (e j) ↔ ∃ t ∈ Icc (-3 : ℝ) 3,
      x = thinArc B.tube B.turn B.strip b η R a g j t ∨
        x = mirror ρ B.turn (thinArc B.tube B.turn B.strip b η R a g j t) := fun j x => by
    rw [hmem]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      exacts [⟨_, h3 t ht, Or.inl rfl⟩, ⟨_, h3 t ht, Or.inr rfl⟩]
    · rintro ⟨t, ht, e⟩
      have h4 : t / 3 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h5 : 3 * (t / 3) = t := by ring
      exact e.imp (fun e => ⟨_, h4, by simp only [h5, e]⟩) fun e => ⟨_, h4, by simp only [h5, e]⟩
  obtain ⟨c, hce, hc, hcd, hcdisc, hlong, hband, hlast⟩ := hF.exists_circles_of_mem hT he hed hfr
    hdisc fun j x hx => by
      simp only [← hb, ← hη]
      obtain ⟨t, ht, e⟩ := (hmem' j x).1 hx
      rcases thinArc_cases h ha hD hfeet j ht with ⟨p, hp1, hp2, -, hp0, e'⟩ |
        ⟨i, z, s, hz, hs, -, e'⟩ <;> rw [e'] at e
      · rw [mirror_rimPoint h ⟨by linarith [hp2.1, Real.pi_pos], by linarith [hp2.2, Real.pi_pos]⟩]
          at e
        refine Or.inl (e.elim (fun e => ⟨p, hp1, ⟨by linarith [hp2.1, Real.pi_pos], hp2.2⟩, hp0, e⟩)
          fun e => ⟨(p.1, -p.2), hp1, ⟨neg_lt_neg hp2.2, by
            simp only
            linarith [hp2.1, Real.pi_pos]⟩, fun h0 => hp0 (neg_eq_zero.1 h0), e⟩)
      · have h5 := (Real.cos_pos_of_mem_Ioo (abs_lt.1 hs)).ne'
        rw [mirror_sidePoint h] at e
        refine Or.inr ⟨i, z, ?_⟩
        rcases e with e | e
        · exact ⟨_, hz, by rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re], e⟩
        · exact ⟨_, hz, by rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub,
            neg_ne_zero], e⟩
  have hlift : ∀ j t, ∃ p, t ∈ Icc (-3 : ℝ) 3 →
      B.inclusion p = thinArc B.tube B.turn B.strip b η R a g j t := fun j t => by
    by_cases ht : t ∈ Icc (-3 : ℝ) 3
    · obtain ⟨u, hu⟩ := (hmem' j _).2 ⟨t, ht, Or.inl rfl⟩
      exact ⟨c j u, fun _ => (congrFun (hce j) u).trans hu⟩
    · exact ⟨c j 1, fun h => absurd h ht⟩
  choose γ hγ using hlift
  refine ⟨c, γ, hc, hcd, hcdisc, hlong, hband, hlast, hγ, fun j p => ?_⟩
  rw [← B.injective_inclusion.mem_set_image, ← range_comp, hce, hmem']
  constructor
  · rintro ⟨t, ht, e | e⟩
    · exact Or.inl ⟨t, ht, B.injective_inclusion ((hγ j t ht).trans e.symm)⟩
    · exact Or.inr ⟨t, ht, by rw [hγ j t ht, e]⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, e⟩)
    · exact ⟨t, ht, Or.inl (hγ j t ht)⟩
    · exact ⟨t, ht, Or.inr (by rw [e, hγ j t ht])⟩

end RefinedNotions.OpenBookClass

end
