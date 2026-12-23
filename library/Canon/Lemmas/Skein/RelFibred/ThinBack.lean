/-
Regularity of a closed band germ passes back to the relative band germ of its rectangles.
-/
import Canon.Lemmas.Skein.RelFibred.CollarRegular
import Canon.Lemmas.Skein.RelFibred.SameGermsRel
import Canon.Lemmas.Skein.RelFibred.ThinWitness

/-!
# Back from a regular closed germ to a regular relative germ

Let `p : W → F` be a smoothly fibred map with a section `s` from an oriented three-manifold to a
surface with boundary.  A relative framed link with collars at the framed points is read through
a closed band germ: each rectangle is replaced by a thin band around a stadium inside it
(`Skein.RelFibred.thinGerm`).  This file goes back: if the closed band germ is regular, the
relative band germ of its rectangles is regular, as soon as it is clean over the zone of its
collars.  Over the zone there are only the collars, which lie flat in the section
(`Skein.RelFibred.IsRelBandGerm.isRegularGermOnOver_zone`); off the zone the germs of the
rectangles are germs of the closed system
(`Skein.RelFibred.germsOver_compl_zone_of_stadium`), and regularity passes along germs
(`Skein.RelFibred.IsRelBandGerm.isRegularGermOnOver_of_germsOver`).

## Main results

* `Skein.RelFibred.IsRegularGermOnOver.union`: a system of germs which is regular over two
  subsets of the surface is regular over their union.
* `Skein.RelFibred.isRegularGermOn_of_isRegularGerm_of_stadium`: the relative band germ of the
  rectangles of a regular closed band germ is regular.
* `Skein.RelFibred.isRegularGermOn_of_isRegularGerm_thinGerm`: a clean relative band germ whose
  thin germ is regular is regular.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {n m : ℕ}
  {δ w : ℝ}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A system of germs which is regular over two subsets of the surface is regular over their
union. -/
theorem IsRegularGermOnOver.union {N : ℕ} {g : Fin N → ℝ × ℝ → W} {per : Fin N → Bool}
    {Q Q' : Set F} (h : IsRegularGermOnOver o p g per Q)
    (h' : IsRegularGermOnOver o p g per Q') : IsRegularGermOnOver o p g per (Q ∪ Q') :=
  ⟨⟨fun e ψ hψ x σ hσ hQ => hQ.elim (h.1.1 e ψ hψ x σ hσ) (h'.1.1 e ψ hψ x σ hσ),
    fun e ψ hψ x y σ hσ σ' hσ' hQ =>
      hQ.elim (h.1.2.1 e ψ hψ x y σ hσ σ' hσ') (h'.1.2.1 e ψ hψ x y σ hσ σ' hσ'),
    fun x y z σ hσ σ' hσ' σ'' hσ'' hQ =>
      hQ.elim (h.1.2.2 x y z σ hσ σ' hσ' σ'' hσ'') (h'.1.2.2 x y z σ hσ σ' hσ' σ'' hσ'')⟩,
    fun e ψ hψ x σ hσ hQ => hQ.elim (h.2 e ψ hψ x σ hσ) (h'.2 e ψ hψ x σ hσ)⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Back from a regular closed band germ to a regular relative band germ.**  Let `p : W → F`
be smoothly fibred with a section `s`, the framed points in standard position.  Let `g` be a
regular closed band germ whose last `m` germs are, on the first half of their period, the
straight strips `(s, t) ↦ a j (stadiumLam δ s, w t / (1 + t²))` of rectangles `a j`.  If the
first `n` germs of `g` and the rectangles form a relative band germ with collars of size `δ`
which is clean over the zone of size `δ`, then this relative band germ is regular. -/
theorem isRegularGermOn_of_isRegularGerm_of_stadium {g : Fin (n + m) → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hw : 0 < w)
    (hrel : IsRelBandGerm I s χ δ (fun i => g (Fin.castAdd m i)) a)
    (hvis : ∀ j, ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ∀ t,
      g (Fin.natAdd n j) (σ, t) = a j (Real.stadiumLam δ σ, w * t / (1 + t ^ 2)))
    (hclean : IsClean p s χ δ (fun i => g (Fin.castAdd m i)) a) (hg : IsRegularGerm o p g) :
    IsRegularGermOn o p (relGerm (fun i => g (Fin.castAdd m i)) a) (relPer n m) := by
  have hcol := hrel.isCollared
  have hW := germsOver_compl_zone_of_stadium hps.proj_section hcol.1 hcol.2.1 hw hcol
    (by linarith [hcol.1]) le_rfl hvis
  have hreg : IsRegularGermOver o p g (zone χ δ)ᶜ :=
    ⟨⟨fun e ψ hψ i σ _ => hg.2.1.1 e ψ hψ i σ (mem_univ _),
      fun e ψ hψ i j σ σ' _ => hg.2.1.2.1 e ψ hψ i j σ σ' (mem_univ _),
      fun i j l σ σ' σ'' _ => hg.2.1.2.2 i j l σ σ' σ'' (mem_univ _)⟩,
      fun e ψ hψ i σ _ => hg.2.2 e ψ hψ i σ⟩
  have h := (hrel.isRegularGermOnOver_zone hp hps hst hclean le_rfl).union
    (hrel.isRegularGermOnOver_of_germsOver hps hst hW hg.1.isGermSystem
      (isRegularGermOnOver_true.2 hreg))
  rw [union_compl_self] at h
  exact isRegularGermOnOver_univ.1 h

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **A clean relative band germ whose thin germ is regular is regular**: the thin germ of its
closed bands and of the stadia of sizes `δ` and `w` in its rectangles, `δ` the size of the
collars. -/
theorem isRegularGermOn_of_isRegularGerm_thinGerm {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hw : 0 < w) (hrel : IsRelBandGerm I s χ δ b a)
    (hclean : IsClean p s χ δ b a) (hg : IsRegularGerm o p (thinGerm δ w b a)) :
    IsRegularGermOn o p (relGerm b a) (relPer n m) := by
  have hcol := hrel.isCollared
  have e : (fun i => thinGerm δ w b a (Fin.castAdd m i)) = b :=
    funext fun i => thinGerm_castAdd δ w b a i
  have h := isRegularGermOn_of_isRegularGerm_of_stadium (g := thinGerm δ w b a) (a := a) hp hps
    hst hw (by rwa [e]) (fun j σ hσ t => by
      rw [thinGerm_natAdd]
      change a j (Real.stadium δ w (σ, t)) = _
      rw [Real.stadium_of_mem_Icc hcol.1 hcol.2.1 w hσ t]) (by rwa [e]) hg
  rwa [e] at h

end Skein.RelFibred
