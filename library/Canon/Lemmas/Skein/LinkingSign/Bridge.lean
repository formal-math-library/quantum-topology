/-
Null-homologous framed links and the class modulo 2.
-/
import Canon.Lemmas.Skein.LinkingSign.ClassTransport
import Canon.Lemmas.Skein.LinkingSign.Defs

/-!
# Null-homologous framed links and the class modulo 2

A framed link of a connected manifold is null-homologous modulo two, in the sense of path
transports (`Skein.FramedLink.IsNull`: every path transport of the manifold with values in
`{1, -1}` has the product `1` over the centre lines of every family of bands sweeping out the
link), exactly when its class modulo 2 (`Skein.FramedLink.modTwoClass`) is `1`.

## Main results

* `Skein.IsBandFamily.toFun_circleLoop_coreLoop`: the transport of the core loop of a band is
  the transport of its centre line.
* `Skein.IsBandFamily.isNull_iff_modTwoClass_eq_one`: a family of bands sweeping out the framed
  link `L` is null exactly when the class modulo 2 of `L` is `1`.
* `Skein.FramedLink.modTwoClass_eq_one_iff_isNull`: the class modulo 2 of a framed link is `1`
  exactly when the link is null-homologous modulo two.
* `Skein.FramedLink.isNull_iff_of_bandSet_eq`: for a framed link, one null family of bands
  sweeping it out is enough.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {b : Fin n → ℝ × ℝ → M}

/-- The transport of the core loop of a band, run once around the circle, is the transport of
the centre line of the band. -/
theorem IsBandFamily.toFun_circleLoop_coreLoop {G : Type*} [Group G] (hb : IsBandFamily I b)
    (ρ : PathTransport M G) (i : Fin n) :
    ρ.toFun (FundamentalGroup.circleLoop (hb.coreLoop i)) = ρ.toFun (hb.levelLoop i 0) :=
  ρ.toFun_congr _ _ fun t => hb.coreLoop_exp i t

variable [T2Space M] [IsManifold I ∞ M] [ConnectedSpace M]

/-- A family of bands sweeping out a framed link of a connected manifold is null, every path
transport with values in `{1, -1}` having the product `1` over its centre lines, exactly when
the class modulo 2 of the link is `1`. -/
theorem IsBandFamily.isNull_iff_modTwoClass_eq_one (hb : IsBandFamily I b)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) (x : M) :
    hb.IsNull ↔ L.modTwoClass x = 1 := by
  rw [(FramedLink.hasCores_coreLoop hb hL).modTwoClass_eq_one_iff_forall_pathTransport x]
  exact forall_congr' fun ρ => by simp only [hb.toFun_circleLoop_coreLoop]

/-- **Null-homologous modulo two is class `1`.**  The class modulo 2 of a framed link of a
connected manifold is `1` exactly when the link is null-homologous modulo two: every path
transport of the manifold with values in `{1, -1}` has the product `1` over the centre lines of
every family of bands sweeping out the link. -/
theorem FramedLink.modTwoClass_eq_one_iff_isNull (x : M) (L : FramedLink I M) :
    L.modTwoClass x = 1 ↔ L.IsNull := by
  constructor
  · intro h n b hb hL
    exact (hb.isNull_iff_modTwoClass_eq_one hL x).2 h
  · intro h
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    exact (hb.isNull_iff_modTwoClass_eq_one hL x).1 (h n b hb hL)

/-- For a framed link of a connected manifold, one null family of bands sweeping it out is
enough: the link is null-homologous modulo two exactly when the given family is null. -/
theorem FramedLink.isNull_iff_of_bandSet_eq (hb : IsBandFamily I b) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) : L.IsNull ↔ hb.IsNull := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  rw [← L.modTwoClass_eq_one_iff_isNull x, hb.isNull_iff_modTwoClass_eq_one hL x]

end Skein
