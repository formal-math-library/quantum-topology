/-
Official links on a marked surface have models whose curves lie in the interior.
-/
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.BoundaryPush
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.OfficialCurves
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.SameCurves
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.SameImage

/-!
# Models of official links

An official link on a marked surface may touch the boundary. A push of the surface off its boundary
takes its curves to the curves of a link in the sense of `Canon.MarkedSurface.Link`, whose heights
compare as the official crossing data tell. Such a link is a model of the official link.

## Main definitions and results

* `Published3.Links.MarkedLink.IsModel`: the models of an official link.
* `Published3.Links.MarkedLink.exists_isModel`: every official link has a model.
* `Published3.Links.MarkedLink.IsModel.isHomotopic`: two models of a link are homotopic.
* `Published3.Links.MarkedLink.exists_isModel_toLink`: the official link of a link has a model that
  is homotopic to the link.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface _root_.Skein.HomotopicMulticurves
open _root_.Skein (MulticurveLink multicurveStrands)
open _root_.Skein.MulticurveLink (normParam revParam strandAt)

/-- The plane has dimension two. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {S : Canon.MarkedSurface}

section Rank

variable (X : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier))

open Classical in
/-- The number of the strands at or below a strand. -/
def rank (a : X.curves × ℝ) : ℕ := {b | X.Over a b}.ncard

open Classical in
/-- The ranks of the strands through one point compare as the strands. -/
theorem rank_le_rank_iff {p : S.carrier} {a b : X.curves × ℝ}
    (ha : a ∈ multicurveStrands X.curves p) (hb : b ∈ multicurveStrands X.curves p) :
    rank X b ≤ rank X a ↔ X.Over a b := by
  have hfin : ∀ {a}, a ∈ multicurveStrands X.curves p → {b | X.Over a b}.Finite := fun {a} ha =>
    (finite_multicurveStrands X.transverse p).subset fun x hx => by
      obtain ⟨q, h1, h2⟩ := X.mem_of_over _ _ hx
      exact (h1.2.symm.trans ha.2 : q = p) ▸ h2
  refine ⟨fun h => ?_, fun h => ncard_le_ncard (fun x hx => X.over_trans _ _ _ h hx) (hfin ha)⟩
  by_contra hab
  have hba := (X.over_total p a ha b hb).resolve_left hab
  refine absurd h (not_le.2 (ncard_lt_ncard ⟨fun x hx => X.over_trans _ _ _ hba hx, fun hs => ?_⟩
    (hfin hb)))
  exact hab (hs ((X.over_total p b hb b hb).elim id id))

end Rank

open Classical in
/-- The link `K` is a model of the official link `X`, with its curves numbered by `f` and some of
them run backwards, as `r` tells: its curves are the images of the official ones under `P`, and its
heights compare as the official crossing data tell. -/
structure IsModel (P : S.carrier → S.carrier)
    (X : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier)) (K : Link S)
    (f : Fin K.numCurves ≃ X.curves) (r : Fin K.numCurves → Bool) : Prop where
  isArc_eq : ∀ i, K.isArc i = !(f i).1.loop
  curve_eq : ∀ i, ∀ t ∈ paramDomain (K.isArc i),
    K.curve i t = P ((f i).1.toFun (revParam (r i) t))
  height_le_iff : ∀ i j, ∀ t ∈ paramDomain (K.isArc i), ∀ u ∈ paramDomain (K.isArc j),
    (f i).1.toFun (revParam (r i) t) = (f j).1.toFun (revParam (r j) u) →
    (K.height j u ≤ K.height i t ↔
      X.Over (strandAt (f i) (revParam (r i) t)) (strandAt (f j) (revParam (r j) u)))

open Classical in
/-- **Two models of one official link are homotopic.** -/
theorem IsModel.isHomotopic {P : S.carrier → S.carrier} (hP : Function.Injective P)
    {X : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier)} {K K' : Link S}
    {f : Fin K.numCurves ≃ X.curves} {r : Fin K.numCurves → Bool}
    {f' : Fin K'.numCurves ≃ X.curves} {r' : Fin K'.numCurves → Bool} (h : IsModel P X K f r)
    (h' : IsModel P X K' f' r') : K.IsHomotopic K' := by
  set e := f.trans f'.symm with he
  have hf : ∀ i, f' (e i) = f i := fun i => f'.apply_symm_apply _
  have hA : ∀ i, K'.isArc (e i) = K.isArc i := fun i => by rw [h'.isArc_eq, hf, h.isArc_eq]
  have hr : ∀ i t, revParam (r' (e i)) (revParam (r i ^^ r' (e i)) t) = revParam (r i) t :=
    fun i t => by cases r i <;> cases r' (e i) <;> simp [revParam]
  have hmem : ∀ i b, ∀ t ∈ paramDomain (K.isArc i), revParam b t ∈ paramDomain (K'.isArc (e i)) :=
    fun i b t ht => hA i ▸ revParam_mem b ht
  refine isHomotopic_of_curve_eq e (fun i => r i ^^ r' (e i)) hA (fun i t ht => ?_)
    fun i j t ht u hu c => ?_
  · rw [h'.curve_eq _ _ (hmem i _ t ht), hf, hr, h.curve_eq i t ht]
  · rw [h.curve_eq i t ht, h.curve_eq j u hu] at c
    rw [h.height_le_iff i j t ht u hu (hP c), h'.height_le_iff _ _ _ (hmem i _ t ht) _
      (hmem j _ u hu) (by rw [hf, hf, hr, hr]; exact hP c), hf, hf, hr, hr]

variable {Q : ℝ → S.carrier → S.carrier} (hQ : IsPush univ Q)
include hQ

/-- **Every official link has a model.** -/
theorem exists_isModel (X : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier)) :
    ∃ K f, IsModel (Q 1) X K f fun _ => false := by
  classical
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let m : Fin (Fintype.card X.curves) ≃ X.curves := (Fintype.equivFin X.curves).symm
  have hc := isRegular_of_members X.transverse m
  have hΦ := (hQ.isRegularFamily hc.isRegularFamily (σ := fun _ => 1) contDiff_const
    fun _ => h1).contMDiffOn
  have hT := hQ.isTransverseMulticurve h1 hc (.inl one_pos)
  obtain ⟨h, hh, hcmp⟩ := exists_isFamilyHeight hΦ (fun _ => hT)
    (v := fun i t => rank X (strandAt (m i) t)) (fun i hi t => by
      have hl : (m i).1.loop = true := by simpa using hi
      simp [strandAt, normParam, hl]) fun i j t u hZ he => by
      have ht := innerDomain_subset _ hZ.1
      have hu := innerDomain_subset _ hZ.2.1
      have e : (m j).1.toFun u = (m i).1.toFun t := hQ.injective 1 h1 hZ.2.2.1
      have ha := strandAt_mem (m i) ht
      have hb := strandAt_mem (m j) hu
      rw [e] at hb
      have he' := Nat.cast_injective (R := ℝ) he
      obtain ⟨h2, k, hk, -⟩ := eq_of_strandAt_eq (X.over_antisymm _ (hc.notMem i t hZ.1) _ ha _ hb
        ((rank_le_rank_iff X ha hb).1 he'.ge) ((rank_le_rank_iff X hb ha).1 he'.le))
      exact hZ.2.2.2 ⟨m.injective h2, k, hk⟩
  refine ⟨(hh.family hΦ fun _ => hT).link 0, m, fun i => rfl, fun i t _ => rfl,
    fun i j t ht u hu e => (hcmp i j t ht u hu (congrArg (Q 1) e)).trans ?_⟩
  rw [Nat.cast_le]
  exact rank_le_rank_iff X (strandAt_mem (m i) ht) (e ▸ strandAt_mem (m j) hu)

/-- **A model of the official link of a link** is homotopic to the link. -/
theorem exists_isModel_toLink (L : Link S) :
    ∃ K, L.IsHomotopic K ∧ ∃ f, IsModel (Q 1) (toLink L) K f fun _ => false := by
  have hc := (isTransverseMulticurve_iff.1 L.isTransverse).1
  have hΦ := (hQ.isRegularFamily hc.isRegularFamily contDiff_clock clock_mem).contMDiffOn
  have hT := fun s => hQ.isTransverseMulticurve (clock_mem s) hc (.inr L.isTransverse)
  have hh : IsFamilyHeight L.isArc (fun i s t => Q (clock s) (L.curve i t))
      fun i _ t => L.height i t :=
    ⟨fun i => (L.continuous_height i).comp continuous_snd, fun i _ hi => L.periodic_height i hi,
      fun s i j t ht u hu e => L.height_ne i j t ht u hu (hQ.injective _ (clock_mem s) e),
      fun _ _ _ _ _ => rfl⟩
  let G := hh.family hΦ hT
  have h0 : L.IsHomotopic (G.link 0) := isHomotopic_of_curve_eq (K' := G.link 0) (Equiv.refl _)
    (fun _ => false) (fun _ => rfl) (fun i t _ => (congrArg (Q · (L.curve i t)) clock_zero).trans
      (hQ.zero _)) fun _ _ _ _ _ _ _ => Iff.rfl
  have hp : ∀ i : Fin L.numCurves, ∀ t ∈ paramDomain (L.isArc i),
      (linkMember L i).1.toFun t = L.curve i t := fun i t ht => param_of_mem ht
  refine ⟨G.link 1, .trans _ _ _ h0 (isHomotopic_family G), linkMember L,
    fun i => (Bool.not_not _).symm, fun (i : Fin L.numCurves) t ht => ?_,
    fun (i j : Fin L.numCurves) t ht u hu e => (over_strandAt_iff L ht hu ?_).symm⟩
  · exact (congrArg (Q · (L.curve i t)) clock_one).trans (congrArg (Q 1) (hp i t ht).symm)
  · exact (hp i t ht).symm.trans (Eq.trans e (hp j u hu))

end Published3.Links.MarkedLink
