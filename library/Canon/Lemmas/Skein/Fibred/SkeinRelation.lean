/-
The Kauffman relations for the value of a framed link in a fibred three-manifold.
-/
import Canon.Lemmas.Skein.Fibred.LinkValue
import Canon.Lemmas.Skein.Fibred.SkeinPosition
import Canon.Lemmas.Skein.Fibred.LoopPosition
import Canon.Lemmas.Skein.Fibred.StandardRegular
import Canon.Lemmas.Skein.Fibred.LoopRegular
import Canon.Lemmas.Skein.Fibred.StandardStable
import Canon.Lemmas.Skein.Fibred.StandardShadow
import Canon.Lemmas.Skein.Fibred.StandardTwist
import Canon.Lemmas.Skein.Fibred.LoopShadow

/-!
# The Kauffman relations for the value of a framed link

Let `p : M → F` be a smoothly fibred map from an oriented three-manifold to a surface.  The value
of framed links satisfies the two Kauffman relations: the values of the three links of a skein
triple are related by the skein relation, and the value of the union of a framed link with a
trivial framed knot is `-(A² + A⁻²)` times the value of the link.

Both are proved in a standard position: a smooth family of diffeomorphisms of `M` carries the
coordinate ball of the relation onto a column of a fibre chart, where the links are swept out by
standard germs whose shadow diagrams form a Kauffman triple, or differ by a trivial loop, and
whose half-twist numbers agree.

## Main results

* `Skein.Fibred.IsLinkValue.eq_of_isSkeinTriple`: the skein relation.
* `Skein.Fibred.IsLinkValue.eq_of_isTrivialUnion`: the trivial component.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold I ∞ M] in
/-- The composition of two smooth families of diffeomorphisms starting at the identity. -/
theorem exists_diffeomorph_family_comp {Ξ Ψ : ℝ → M ≃ₘ⟮I, I⟯ M}
    (hΞ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × M => Ξ z.1 z.2) (hΞ0 : ∀ x, Ξ 0 x = x)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × M => Ψ z.1 z.2) (hΨ0 : ∀ x, Ψ 0 x = x) :
    ∃ Θ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Θ z.1 z.2) ∧
      (∀ x, Θ 0 x = x) ∧ ∀ x, Θ 1 x = Ψ 1 (Ξ 1 x) := by
  refine ⟨fun u => (Ξ u).trans (Ψ u), ?_, fun x => ?_, fun x => rfl⟩
  · exact hΨ.comp (contMDiff_fst.prodMk hΞ)
  · show Ψ 0 (Ξ 0 x) = x
    rw [hΞ0, hΨ0]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A map applied to an appended family of maps. -/
theorem append_comp {n : ℕ} (g : Fin n → ℝ × ℝ → M) (a : ℝ × ℝ → M) (Ψ : M → M) :
    (Fin.append (fun i q => Ψ (g i q)) fun _ : Fin 1 => fun q => Ψ (a q)) =
      fun i q => Ψ ((Fin.append g fun _ : Fin 1 => a) i q) := by
  funext i
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]
  | right j => simp only [Fin.append_right]

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **The skein relation.**  The values of the three links of a skein triple satisfy the
Kauffman relation. -/
theorem IsLinkValue.eq_of_isSkeinTriple [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li)
    {xp x0 xi : LoopSkein T R A (∅ : Set F)} (hxp : IsLinkValue R A T o p Lp xp)
    (hx0 : IsLinkValue R A T o p L0 x0) (hxi : IsLinkValue R A T o p Li xi) :
    xp = (A : R) • x0 + ((A⁻¹ : Rˣ) : R) • xi := by
  obtain ⟨Ξ, e, ψ, np, n0, ni, bp, b0, bi, hΞ, hΞ0, hbp, hLp, hb0, hL0, hbi, hLi, hc, hs0,
    hsi⟩ := exists_isCrossingGerm_of_isSkeinTriple hp.1 h
  have hψ := hc.chart
  have hgp : IsBandGerm I fun i q => Ξ 1 (bp i q) := hbp.isBandGerm.comp_diffeomorph (Ξ 1)
  have hg0 : IsBandGerm I fun i q => Ξ 1 (b0 i q) := hb0.isBandGerm.comp_diffeomorph (Ξ 1)
  have hgi : IsBandGerm I fun i q => Ξ 1 (bi i q) := hbi.isBandGerm.comp_diffeomorph (Ξ 1)
  have hQ : IsClosed (e.symm '' {v | |v 0| ≤ 13 / 5 ∧ |v 1| ≤ 13 / 5}) :=
    (hψ.isCompact_symm_image (isCompact_plane_closedBox _)).isClosed
  have hW : IsOpen (e.symm '' {v | |v 0| < 27 / 10 ∧ |v 1| < 27 / 10}) :=
    e.isOpen_image_symm_of_subset_target (isOpen_plane_box _)
      (by rw [hψ.target_eq]; exact subset_univ _)
  have hQW : e.symm '' {v | |v 0| ≤ 13 / 5 ∧ |v 1| ≤ 13 / 5} ⊆
      e.symm '' {v | |v 0| < 27 / 10 ∧ |v 1| < 27 / 10} :=
    image_mono fun v hv => ⟨lt_of_le_of_lt hv.1 (by norm_num), lt_of_le_of_lt hv.2 (by norm_num)⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨQ, -, hreg, -⟩ := exists_diffeomorph_family_isRegularGerm hp
    (ι := Option Bool)
    (n := fun j => match j with
      | none => np
      | some true => n0
      | some false => ni)
    (g := fun j => match j with
      | none => fun i q => Ξ 1 (bp i q)
      | some true => fun i q => Ξ 1 (b0 i q)
      | some false => fun i q => Ξ 1 (bi i q))
    (by
      rintro (_ | _ | _)
      · exact hgp
      · exact hgi
      · exact hg0)
    hQ hW hQW
    (by
      rintro (_ | _ | _)
      · exact hc.isRegularGermOver hgp
      · exact hsi.isRegularGermOver hψ (Or.inr rfl) hgi
      · exact hs0.isRegularGermOver hψ (Or.inl rfl) hg0)
    (κ := Empty) (K := fun k => k.elim) (U := fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim)
  have rp : IsRegularGerm o p fun i q => Ψ 1 (Ξ 1 (bp i q)) := hreg none
  have r0 : IsRegularGerm o p fun i q => Ψ 1 (Ξ 1 (b0 i q)) := hreg (some true)
  have ri : IsRegularGerm o p fun i q => Ψ 1 (Ξ 1 (bi i q)) := hreg (some false)
  have hc' : IsCrossingGerm o p e ψ (13 / 5) fun i q => Ψ 1 (Ξ 1 (bp i q)) :=
    hc.comp_diffeomorph (by norm_num) (Ψ 1) (hΨQ 1)
  have hs0' : IsSmoothingGerm p e ψ (13 / 5) zeroArcs (fun i q => Ψ 1 (Ξ 1 (bp i q)))
      fun i q => Ψ 1 (Ξ 1 (b0 i q)) :=
    hs0.comp_diffeomorph hψ hg0 (by norm_num) (by norm_num) (Ψ 1) (hΨQ 1)
  have hsi' : IsSmoothingGerm p e ψ (13 / 5) inftyArcs (fun i q => Ψ 1 (Ξ 1 (bp i q)))
      fun i q => Ψ 1 (Ξ 1 (bi i q)) :=
    hsi.comp_diffeomorph hψ hgi (by norm_num) (by norm_num) (Ψ 1) (hΨQ 1)
  obtain ⟨Θ, hΘ, hΘ0, hΘ1⟩ := exists_diffeomorph_family_comp hΞ hΞ0 hΨ hΨ0
  obtain ⟨yp, hyp⟩ := rp.exists_isValue (R := R) (A := A) (T := T) hp
  obtain ⟨y0, hy0⟩ := r0.exists_isValue (R := R) (A := A) (T := T) hp
  obtain ⟨yi, hyi⟩ := ri.exists_isValue (R := R) (A := A) (T := T) hp
  have ep : xp = yp := IsRegValue.unique hp hT hbp.isBandGerm (hxp np bp hbp hLp)
    ⟨Θ, hΘ, hΘ0, by simpa only [hΘ1] using rp, by simpa only [hΘ1] using hyp⟩
  have e0 : x0 = y0 := IsRegValue.unique hp hT hb0.isBandGerm (hx0 n0 b0 hb0 hL0)
    ⟨Θ, hΘ, hΘ0, by simpa only [hΘ1] using r0, by simpa only [hΘ1] using hy0⟩
  have ei : xi = yi := IsRegValue.unique hp hT hbi.isBandGerm (hxi ni bi hbi hLi)
    ⟨Θ, hΘ, hΘ0, by simpa only [hΘ1] using ri, by simpa only [hΘ1] using hyi⟩
  obtain ⟨Dp, kp, hDp, hkp, rfl⟩ := hyp
  obtain ⟨D0, k0, hD0, hk0, rfl⟩ := hy0
  obtain ⟨Di, ki, hDi, hki, rfl⟩ := hyi
  have hkt : Dp.IsKauffmanTriple D0 Di :=
    hc'.isKauffmanTriple hp (by norm_num) hs0' hsi' rp r0 ri hDp hD0 hDi
  have h0 : kp = k0 := hs0'.halfTwistNumber_eq hp.1 (by norm_num) hc' rp r0 hkp hk0
  have hi : kp = ki := hsi'.halfTwistNumber_eq hp.1 (by norm_num) hc' rp ri hkp hki
  subst h0 hi
  rw [ep, e0, ei, LoopSkein.mk_eq_of_isKauffmanTriple T R A hkt, smul_add, smul_comm (A : R),
    smul_comm ((A⁻¹ : Rˣ) : R)]

/-- **The trivial component.**  The value of the union of a framed link with a trivial
framed knot is `-(A² + A⁻²)` times the value of the link. -/
theorem IsLinkValue.eq_of_isTrivialUnion [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsSmoothlyFibred o p)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {L L' : FramedLink I M} (h : IsTrivialUnion o L L')
    {x x' : LoopSkein T R A (∅ : Set F)} (hx : IsLinkValue R A T o p L x)
    (hx' : IsLinkValue R A T o p L' x') :
    x' = (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) • x := by
  obtain ⟨Ξ, e, ψ, n, b, a, hΞ, hΞ0, hb, hL, hb', hL', hl⟩ :=
    exists_isLoopGerm_of_isTrivialUnion hp.1 h
  have hψ := hl.chart
  have hg : IsBandGerm I fun i q => Ξ 1 (b i q) := hb.isBandGerm.comp_diffeomorph (Ξ 1)
  have hg' : IsBandGerm I (Fin.append (fun i q => Ξ 1 (b i q)) fun _ : Fin 1 => fun q =>
      Ξ 1 (a q)) := by
    rw [append_comp]
    exact hb'.isBandGerm.comp_diffeomorph (Ξ 1)
  have hQ : IsClosed (e.symm '' {v | |v 0| ≤ 13 / 5 ∧ |v 1| ≤ 13 / 5}) :=
    (hψ.isCompact_symm_image (isCompact_plane_closedBox _)).isClosed
  have hW : IsOpen (e.symm '' {v | |v 0| < 27 / 10 ∧ |v 1| < 27 / 10}) :=
    e.isOpen_image_symm_of_subset_target (isOpen_plane_box _)
      (by rw [hψ.target_eq]; exact subset_univ _)
  have hQW : e.symm '' {v | |v 0| ≤ 13 / 5 ∧ |v 1| ≤ 13 / 5} ⊆
      e.symm '' {v | |v 0| < 27 / 10 ∧ |v 1| < 27 / 10} :=
    image_mono fun v hv => ⟨lt_of_le_of_lt hv.1 (by norm_num), lt_of_le_of_lt hv.2 (by norm_num)⟩
  obtain ⟨hregL, hregL'⟩ := hl.isRegularGermOver hg'
  obtain ⟨Ψ, hΨ, hΨ0, hΨQ, -, hreg, -⟩ := exists_diffeomorph_family_isRegularGerm hp
    (ι := Bool) (n := fun j => cond j n (n + 1))
    (g := fun j => match j with
      | true => fun i q => Ξ 1 (b i q)
      | false => Fin.append (fun i q => Ξ 1 (b i q)) fun _ : Fin 1 => fun q => Ξ 1 (a q))
    (by
      rintro (_ | _)
      · exact hg'
      · exact hg)
    hQ hW hQW
    (by
      rintro (_ | _)
      · exact hregL'
      · exact hregL)
    (κ := Empty) (K := fun k => k.elim) (U := fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim)
  have r : IsRegularGerm o p fun i q => Ψ 1 (Ξ 1 (b i q)) := hreg true
  have r'₀ : IsRegularGerm o p fun i q => Ψ 1 ((Fin.append (fun i q => Ξ 1 (b i q))
      fun _ : Fin 1 => fun q => Ξ 1 (a q)) i q) := hreg false
  have hl' : IsLoopGerm o p e ψ (13 / 5) (fun i q => Ψ 1 (Ξ 1 (b i q)))
      fun q => Ψ 1 (Ξ 1 (a q)) :=
    hl.comp_diffeomorph (by norm_num) (by norm_num) (Ψ 1) (hΨQ 1)
  have r' : IsRegularGerm o p (Fin.append (fun i q => Ψ 1 (Ξ 1 (b i q)))
      fun _ : Fin 1 => fun q => Ψ 1 (Ξ 1 (a q))) := by
    rw [append_comp]
    exact r'₀
  obtain ⟨Θ, hΘ, hΘ0, hΘ1⟩ := exists_diffeomorph_family_comp hΞ hΞ0 hΨ hΨ0
  obtain ⟨y, hy⟩ := r.exists_isValue (R := R) (A := A) (T := T) hp
  obtain ⟨y', hy'⟩ := r'.exists_isValue (R := R) (A := A) (T := T) hp
  have e1 : x = y := IsRegValue.unique hp hT hb.isBandGerm (hx n b hb hL)
    ⟨Θ, hΘ, hΘ0, by simpa only [hΘ1] using r, by simpa only [hΘ1] using hy⟩
  have e2 : x' = y' := by
    refine IsRegValue.unique hp hT hb'.isBandGerm (hx' (n + 1) _ hb' hL') ⟨Θ, hΘ, hΘ0, ?_, ?_⟩
    · have h3 := r'
      rw [append_comp, append_comp] at h3
      simpa only [hΘ1] using h3
    · have h3 := hy'
      rw [append_comp, append_comp] at h3
      simpa only [hΘ1] using h3
  obtain ⟨D, k, hD, hk, rfl⟩ := hy
  obtain ⟨D', k', hD', hk', rfl⟩ := hy'
  have hrem : IsLoopRemovalOf T D' D :=
    hl'.isLoopRemovalOf hp hT (by norm_num) r r' hD hD'
  have hkk : k = k' := hl'.halfTwistNumber_eq hp.1 (by norm_num) r r' hk hk'
  subst hkk
  rw [e1, e2, LoopSkein.mk_eq_of_isLoopRemovalOf T R A hrem, smul_comm]

end Skein.Fibred
