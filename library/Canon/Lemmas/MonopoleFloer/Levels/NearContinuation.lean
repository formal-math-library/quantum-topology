/-
Continuation maps between the complexes of a path of data at near times.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantMaps
import Canon.Lemmas.MonopoleFloer.Levels.InvertibleMaps
import Canon.Lemmas.MonopoleFloer.Levels.LineComposites
import Canon.Lemmas.MonopoleFloer.Levels.LineHolonomy
import Canon.Lemmas.MonopoleFloer.Levels.MovedLines
import Canon.Lemmas.MonopoleFloer.Levels.StandardExists
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Action
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.ActionCommutes

/-!
# Continuation maps at near times

The complexes of a path of data at two near times, with small perturbations, are homotopy
equivalent.  The maps commute with the action of `U` on homology.  The pairs of critical classes
which belong to their entries and to those of the homotopies are controlled.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_continuation`
* `FurtherProofs.MonopoleKnot.DataPath.exists_action_sub_eq`: the homotopy for the action of `U`.
-/

open MonopoleFloer Set Manifold Module
open scoped Manifold ContDiff
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SpincBundle.Continuation

/-- **A homotopy inverse** of a map which commutes with `U` on homology does so, too. -/
private theorem sub_mem_range {C C' : Type*} [AddCommGroup C] [AddCommGroup C']
    {d U H : Module.End ℤ C} {d' U' H' : Module.End ℤ C'} {F : C →ₗ[ℤ] C'} {G : C' →ₗ[ℤ] C}
    (hG : G ∘ₗ d' = d ∘ₗ G) (hU : Commute U d) (hU' : Commute U' d')
    (h : G ∘ₗ F - .id = d ∘ₗ H + H ∘ₗ d) (h' : F ∘ₗ G - .id = d' ∘ₗ H' + H' ∘ₗ d')
    (hF : ∀ x, d x = 0 → F (U x) - U' (F x) ∈ LinearMap.range d') {x : C'} (hx : d' x = 0) :
    G (U' x) - U (G x) ∈ LinearMap.range d := by
  have h1 : d (G x) = 0 := by rw [← LinearMap.comp_apply, ← hG, LinearMap.comp_apply, hx, map_zero]
  obtain ⟨z, hz⟩ := hF _ h1
  have h2 : F (G x) - x = d' (H' x) := by simpa [hx] using congr($h' x)
  have h3 : d (U (G x)) = 0 := by
    rw [← Module.End.mul_apply, ← hU.eq, Module.End.mul_apply, h1, map_zero]
  have h4 : G (F (U (G x))) - U (G x) = d (H (U (G x))) := by simpa [h3] using congr($h (U (G x)))
  have h5 (y) : G (d' y) = d (G y) := congr($hG y)
  have h6 : U' (d' (H' x)) = d' (U' (H' x)) := congr($(hU'.eq) (H' x))
  refine ⟨H (U (G x)) - G z - G (U' (H' x)), ?_⟩
  rw [map_sub, map_sub, ← h4, ← h5, ← h5, hz, ← h6, ← h2]
  simp only [map_sub]
  abel

section Maps

variable {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop}
  {N N' N'' : CountedDatum} {j j' : ℤ} {η η' : ℝ}

variable (R) in
/-- The relation `R j η` holds for the critical classes which belong to the entries of `f`. -/
private def IsBounded (j : ℤ) (η : ℝ)
    (f : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)) : Prop :=
  ∀ a b, f (.single a 1) b ≠ 0 → R N.toSliceDatum N'.toSliceDatum j η a b

variable (R) in
/-- A chain map with bounded entries. -/
private def IsChainMap (η : ℝ)
    (f : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)) : Prop :=
  f ∘ₗ N.differential = N'.differential ∘ₗ f ∧ IsBounded R 0 η f

variable (R) in
/-- Two maps are homotopic, by a homotopy with bounded entries. -/
private def IsHomotopic (η : ℝ)
    (f g : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)) : Prop :=
  ∃ H, f - g = H ∘ₗ N.differential + N'.differential ∘ₗ H ∧ IsBounded R 1 η H

variable {f g h : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)}

private theorem IsBounded.add (hf : IsBounded R j η f) (hg : IsBounded R j η g) :
    IsBounded R j η (f + g) := fun a b hab => by
  by_contra h
  refine hab ?_
  rw [LinearMap.add_apply, Finsupp.add_apply, of_not_not (mt (hf a b) h),
    of_not_not (mt (hg a b) h), add_zero]

private theorem IsBounded.smul (hf : IsBounded R j η f) (c : ℤ) : IsBounded R j η (c • f) :=
  fun a b hab => hf a b fun h => hab <| by
    rw [LinearMap.smul_apply, Finsupp.smul_apply, h, smul_zero]

private theorem IsChainMap.smul (hf : IsChainMap R η f) (c : ℤ) : IsChainMap R η (c • f) :=
  ⟨by rw [LinearMap.smul_comp, hf.1, LinearMap.comp_smul], hf.2.smul c⟩

private theorem IsHomotopic.symm (hf : IsHomotopic R η f g) : IsHomotopic R η g f := by
  obtain ⟨H, hH, hb⟩ := hf
  refine ⟨(-1 : ℤ) • H, ?_, hb.smul _⟩
  rw [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add, ← hH, neg_one_smul, neg_sub]

private theorem IsHomotopic.trans (hf : IsHomotopic R η f g) (hg : IsHomotopic R η g h) :
    IsHomotopic R η f h := by
  obtain ⟨H, hH, hb⟩ := hf
  obtain ⟨K, hK, hb'⟩ := hg
  refine ⟨H + K, ?_, hb.add hb'⟩
  rw [← sub_add_sub_cancel f g h, hH, hK, LinearMap.add_comp, LinearMap.comp_add]
  abel

private theorem IsHomotopic.smul (hf : IsHomotopic R η f g) (c : ℤ) :
    IsHomotopic R η (c • f) (c • g) := by
  obtain ⟨H, hH, hb⟩ := hf
  refine ⟨c • H, ?_, hb.smul _⟩
  rw [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add, ← hH, smul_sub]

end Maps

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {t : ℝ}
  {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop}

variable (P) in
/-- The regular data at all times. -/
private def data : Set CountedDatum :=
  {N | ∃ (s : ℝ) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q)
    (hr : ((P.datum s).perturb hq).IsRegular) (d : _), N = P.counted hr d}

section Composites

variable {N N' N'' : P.data} {j j' : ℤ} {η η' : ℝ}
  {f f' : (N.1.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.1.CriticalClass →₀ ℤ)}
  {g g' : (N'.1.CriticalClass →₀ ℤ) →ₗ[ℤ] (N''.1.CriticalClass →₀ ℤ)} (hR : P.IsControl t R)

include hR

private theorem IsControl.mono_homotopic (h : IsHomotopic R η f f') (hη : η ≤ η') :
    IsHomotopic R η' f f' :=
  h.imp fun _ h => ⟨h.1, fun a b hab => hR.mono hη (h.2 a b hab)⟩

private theorem IsControl.comp (hf : IsBounded R j η f) (hg : IsBounded R j' η' g) :
    IsBounded R (j + j') (η + η') (g ∘ₗ f) := fun a c hac => by
  obtain ⟨b, hb, hb'⟩ : ∃ b, f (.single a 1) b ≠ 0 ∧ g (.single b 1) c ≠ 0 := by
    by_contra! h
    refine hac ?_
    rw [LinearMap.comp_apply, ← Finsupp.sum_single (f (.single a 1)), map_finsuppSum,
      Finsupp.sum_apply]
    refine Finset.sum_eq_zero fun b hb =>
      (congrArg (g · c) (Finsupp.smul_single_one _ _).symm).trans ?_
    rw [map_smul, Finsupp.smul_apply, h b (Finsupp.mem_support_iff.1 hb), smul_zero]
  have h1 := hf a b hb
  have h2 := hg b c hb'
  obtain ⟨_, _, _, _, _, _, rfl⟩ := N
  obtain ⟨_, _, _, _, _, _, rfl⟩ := N'
  obtain ⟨_, _, _, _, _, _, rfl⟩ := N''
  exact hR.trans h1 h2

private theorem IsControl.isChainMap_comp (hf : IsChainMap R η f) (hg : IsChainMap R η' g) :
    IsChainMap R (η + η') (g ∘ₗ f) :=
  ⟨by rw [LinearMap.comp_assoc, hf.1, ← LinearMap.comp_assoc, hg.1, LinearMap.comp_assoc],
    hR.comp hf.2 hg.2⟩

private theorem IsControl.comp_left (hf : IsHomotopic R η f f') (hg : IsChainMap R η' g) :
    IsHomotopic R (η + η') (g ∘ₗ f) (g ∘ₗ f') := by
  obtain ⟨H, hH, hb⟩ := hf
  refine ⟨g ∘ₗ H, ?_, hR.comp hb hg.2⟩
  rw [← LinearMap.comp_sub, hH, LinearMap.comp_add, LinearMap.comp_assoc, ← LinearMap.comp_assoc H,
    hg.1, LinearMap.comp_assoc]

private theorem IsControl.comp_right (hf : IsChainMap R η f) (hg : IsHomotopic R η' g g') :
    IsHomotopic R (η + η') (g ∘ₗ f) (g' ∘ₗ f) := by
  obtain ⟨H, hH, hb⟩ := hg
  refine ⟨H ∘ₗ f, ?_, hR.comp hf.2 hb⟩
  rw [← LinearMap.sub_comp, hH, LinearMap.add_comp, LinearMap.comp_assoc, ← hf.1,
    LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- **A map with inverses** on both sides up to homotopy. -/
private theorem IsControl.isHomotopic_id (hη : 0 ≤ η) (hf : IsChainMap R η f)
    {g : (N'.1.CriticalClass →₀ ℤ) →ₗ[ℤ] (N.1.CriticalClass →₀ ℤ)} (hg : IsChainMap R η g)
    {J : Module.End ℤ (N.1.CriticalClass →₀ ℤ)} {J' : Module.End ℤ (N'.1.CriticalClass →₀ ℤ)}
    (hJ : IsChainMap R η J) (hJ' : IsChainMap R η J') (h : IsHomotopic R (η + η) (J ∘ₗ g ∘ₗ f) .id)
    (h' : IsHomotopic R (η + η) ((f ∘ₗ g) ∘ₗ J') .id) :
    IsHomotopic R (5 * η) (f ∘ₗ J ∘ₗ g) .id := by
  have h1 := hR.comp_left h'.symm (hR.isChainMap_comp (hR.isChainMap_comp hg hJ) hf)
  have h2 := hR.comp_left (hR.comp_right (hR.isChainMap_comp hJ' hg) h) hf
  rw [LinearMap.comp_id] at h1
  rw [LinearMap.id_comp] at h2
  exact (hR.mono_homotopic h1 (by linarith)).trans ((hR.mono_homotopic h2 (by linarith)).trans
    (hR.mono_homotopic h' (by linarith)))

/-- **Homotopy equivalences** which commute with `U` on homology. -/
private theorem IsControl.exists_isInvertibleOn (hη : 0 ≤ η) (hf : IsChainMap R η f)
    {g : (N'.1.CriticalClass →₀ ℤ) →ₗ[ℤ] (N.1.CriticalClass →₀ ℤ)} (hg : IsChainMap R η g)
    {J : Module.End ℤ (N.1.CriticalClass →₀ ℤ)} {J' : Module.End ℤ (N'.1.CriticalClass →₀ ℤ)}
    (hJ : IsChainMap R η J) (hJ' : IsChainMap R η J') (h : IsHomotopic R (η + η) (J ∘ₗ g ∘ₗ f) .id)
    (h' : IsHomotopic R (η + η) ((f ∘ₗ g) ∘ₗ J') .id) (hη' : 5 * η ≤ η')
    (hU : ∀ {p p'} (σ : {σ // IsGenericSection N.1.isLocalFrameOn N.1.field N.1.perturbation p σ})
      (σ' : {σ // IsGenericSection N'.1.isLocalFrameOn N'.1.field N'.1.perturbation p' σ}) x,
      N.1.differential x = 0 →
        f (mapOfMatrix (fun a b : N.1.CriticalClass => integralCut N.1.orientation σ a b) x) -
          mapOfMatrix (fun a b : N'.1.CriticalClass => integralCut N'.1.orientation σ' a b) (f x) ∈
            LinearMap.range N'.1.differential) :
    ∃ (G : (N'.1.CriticalClass →₀ ℤ) →ₗ[ℤ] (N.1.CriticalClass →₀ ℤ))
      (H : Module.End ℤ (N.1.CriticalClass →₀ ℤ)) (H' : Module.End ℤ (N'.1.CriticalClass →₀ ℤ)),
      N.1.IsInvertibleOn N'.1 R η' ⊤ f G H ∧ N'.1.IsInvertibleOn N.1 R η' ⊤ G f H' := by
  have hJG := hR.isChainMap_comp hg hJ
  obtain ⟨B, hB, hBb⟩ := hR.isHomotopic_id hη hf hg hJ hJ' h h'
  obtain ⟨A, hA, hAb⟩ := h
  replace hA := hA.trans (add_comm _ _)
  replace hB := hB.trans (add_comm _ _)
  refine ⟨J ∘ₗ g, A, B, ⟨fun _ => congr($(hf.1) _), fun _ => congr($hA _),
    fun σ σ' x _ => hU σ σ' x, fun h => hR.mono (by linarith) (hf.2 _ _ h),
      fun h => hR.mono (by linarith) (hAb _ _ h)⟩,
    ⟨fun _ => congr($(hJG.1) _), fun _ => congr($hB _), fun σ' σ x _ => sub_mem_range hJG.1
      (N.1.commute_integralCut σ) (N'.1.commute_integralCut σ') hA hB (hU σ σ'),
      fun h => hR.mono (by linarith) (hJG.2 _ _ h), fun h => hR.mono (by linarith) (hBb _ _ h)⟩⟩

end Composites

theorem IsStandard.mono {s s' : ℝ} {L : TimeLine s s'} {q q'}
    {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
    {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} {hr d hr' d'} {ρ ρ' : ℝ}
    {n : ℕ} {Q : (P.line L).Family Unit}
    (h : P.IsStandard (hq := hq) (hq' := hq') L hr d hr' d' ρ n Q) (hρ : ρ ≤ ρ') :
    P.IsStandard (hq := hq) (hq' := hq') L hr d hr' d' ρ' n Q :=
  { h with isNearTerm := h.isNearTerm.mono hρ le_rfl }

variable (hR : P.IsControl t R)

include hR

/-- **Maps along slow lines** there and back have an inverse up to homotopy. -/
private theorem exists_comp_inverse {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'} (L : TimeLine s s')
    (L' : TimeLine s' s), L.IsSlow t ρ 1 → L'.IsSlow t ρ 1 →
      ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'},
        (P.datum s).IsSmallChange ρ q → ∀ hr d hr' d' {Q Q'}
        (h : P.IsStandard (hq := hq) (hq' := hq') L hr d hr' d' ρ 4 Q)
        (h' : P.IsStandard (hq := hq') (hq' := hq) L' hr' d' hr d ρ 4 Q'),
        let f := map _ h'.isOver.isCylindrical ∘ₗ map _ h.isOver.isCylindrical
        ∃ J : Module.End ℤ ((P.counted hr d).CriticalClass →₀ ℤ), IsChainMap R η J ∧
          IsHomotopic R (η + η) (J ∘ₗ f) .id ∧ IsHomotopic R (η + η) (f ∘ₗ J) .id := by
  obtain ⟨ρ₁, hρ₁, h1⟩ := exists_sub_comp_eq hR 1 hη
  obtain ⟨ρ₂, hρ₂, h2⟩ := exists_sub_eq hR (1 + 1) hη
  obtain ⟨ρ₃, hρ₃, h3⟩ := exists_inverse hR (1 + 1 + 3) hη
  obtain ⟨ρ₀, hρ₀, h01, h02, h03⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ :=
    ⟨min ρ₁ (min ρ₂ ρ₃), by positivity, by simp, by simp, by simp⟩
  obtain ⟨δ, hδ, h4⟩ := P.exists_isStandard t (1 + 1) hρ₀
  refine ⟨min δ ρ₀, lt_min hδ hρ₀,
    fun {s s'} L L' hL hL' {q q' hq hq'} hqs hr d hr' d' {Q Q'} h h' => ?_⟩
  have hδ' := min_le_left δ ρ₀
  have h0 := min_le_right δ ρ₀
  -- the joined line, and a constant line with the same ends
  obtain ⟨K, hK, h5⟩ := h1 L L' (hL.mono (h0.trans h01)) (hL'.mono (h0.trans h01)) hr d hr' d' hr d
    (h.mono (h0.trans h01)) (h'.mono (h0.trans h01))
  have hK := hK _ hL hL'
  obtain ⟨Q₁, hQ₁⟩ := h4 K (hK.mono hδ') (hqs.mono hδ') (hqs.mono hδ') hr d hr d
  obtain ⟨χ, H, hH⟩ := h5 (hQ₁.mono h01)
  let C : TimeLine s s :=
    { toFun := fun _ => s
      contDiff := contDiff_const
      bound := K.bound
      one_le_bound := K.one_le_bound
      eq_left := fun _ _ => rfl
      eq_right := fun _ _ => rfl }
  have hs : |s - t| ≤ min δ ρ₀ := by
    simpa [L.eq_left (-L.bound - 1) (by linarith)] using hL.norm_sub_le (-L.bound - 1)
  have hC : C.IsSlow t (min δ ρ₀) (1 + 1) :=
    ⟨fun _ => hs, fun _ => by simpa [C] using (lt_min hδ hρ₀).le, fun _ => 0, fun _ _ _ _ _ => rfl⟩
  obtain ⟨Q₂, hQ₂⟩ := h4 C (hC.mono hδ') (hqs.mono hδ') (hqs.mono hδ') hr d hr d
  obtain ⟨χ', H', hH'⟩ := h2 K C rfl (hK.mono (h0.trans h02)) (hC.mono (h0.trans h02)) hr d hr d
    (hQ₁.mono h02) (hQ₂.mono h02)
  obtain ⟨J, A, A', hJ, hA, hA', hJb, hAb, hAb'⟩ :=
    h3 (hs.trans (h0.trans h03)) C (fun _ => rfl) hr d (hQ₂.mono h03)
  have h6 := (IsHomotopic.trans ⟨H', hH'⟩ (IsHomotopic.smul ⟨H, hH⟩ χ')).symm
  have hJ' : IsChainMap R η J := ⟨hJ, hJb⟩
  let N : P.data := ⟨P.counted hr d, _, _, _, hr, d, rfl⟩
  have h7 : η ≤ η + η := le_add_of_nonneg_left hη.le
  refine ⟨((χ' * χ : ℤˣ) : ℤ) • J, hJ'.smul _, ?_, ?_⟩
  · refine (congrArg (IsHomotopic R _ · _) ?_).mp ((hR.comp_left (N := N) (N' := N) (N'' := N)
      h6 hJ').trans (hR.mono_homotopic (N := N) (N' := N) ⟨A, hA, hAb⟩ h7))
    rw [LinearMap.comp_smul, Units.smul_def, LinearMap.comp_smul, smul_smul, LinearMap.smul_comp,
      Units.val_mul]
  · refine (congrArg (IsHomotopic R _ · _) ?_).mp ((hR.comp_right (N := N) (N' := N) (N'' := N)
      hJ' h6).trans (hR.mono_homotopic (N := N) (N' := N) ⟨A', hA', hAb'⟩ h7))
    rw [LinearMap.smul_comp, Units.smul_def, LinearMap.smul_comp, smul_smul, LinearMap.comp_smul,
      Units.val_mul]

/-- **Maps along slow lines** are chain maps with bounded entries. -/
private theorem exists_isChainMap {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'} (L : TimeLine s s'),
    L.IsSlow t ρ 1 → ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
      {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} {hr d hr' d' Q}
      (h : P.IsStandard (hq := hq) (hq' := hq') L hr d hr' d' ρ 4 Q),
        IsChainMap R η (map _ h.isOver.isCylindrical) := by
  obtain ⟨ρ, hρ, h1⟩ := hR.of_solution 4 hη
  refine ⟨ρ, hρ, fun {s s'} L hL {q q' hq hq' hr d hr' d' Q} h => ⟨?_, fun a b hab => ?_⟩⟩
  · exact (differential_comp_map (by simp) (h.isRegularOver.of_withLimits one_le_two
      h.isRegularOver.hasRegularEnds fun x => ⟨x, rfl⟩)).symm
  · have := (P.counted hr' d').isRegular.finite_criticalClass
    obtain ⟨_, v, hv, h2, h3⟩ := exists_isSolution_of_entries_ne_zero
      (hP := h.isOver.isCylindrical) (U := univ) (a := a) (b := b) fun h' =>
        hab ((mapOfMatrix_single_apply _ _ _ _).trans ((one_mul _).trans h'))
    exact h1 L (fun τ => ⟨hL.norm_sub_le τ, hL.norm_deriv_le τ⟩) hr d hr' d' h.metric_eq_one
      h.isOver.isCylindrical h.isNearTerm (by norm_num) hv h2 (by rwa [neg_zero])

/-- **Maps along slow lines** commute with `U` up to a homotopy with bounded entries. -/
theorem exists_action_sub_eq {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'} (L : TimeLine s s'),
    L.IsSlow t ρ 1 → ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
      {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} {hr d hr' d' Q}
      (h : P.IsStandard (hq := hq) (hq' := hq') L hr d hr' d' ρ 4 Q),
      let N := P.counted (hq := hq) hr d
      let N' := P.counted (hq := hq') hr' d'
      ∀ {p p'} (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
        (σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}),
        ∃ A : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ),
          map _ h.isOver.isCylindrical ∘ₗ
              mapOfMatrix (fun a b : N.CriticalClass => integralCut N.orientation σ a b) -
            mapOfMatrix (fun a b : N'.CriticalClass => integralCut N'.orientation σ' a b) ∘ₗ
              map _ h.isOver.isCylindrical = N'.differential ∘ₗ A + A ∘ₗ N.differential ∧
          ∀ a b, A (.single a 1) b ≠ 0 → R N.toSliceDatum N'.toSliceDatum (-1) η a b := by
  obtain ⟨ρ, hρ, h1⟩ := hR.of_solution 4 hη
  refine ⟨ρ, hρ, fun {s s'} L hL {q q' hq hq' hr d hr' d' Q} h {p p'} σ σ' => ?_⟩
  obtain ⟨A, hA, h2⟩ := exists_map_action_sub_eq (by simp) h.isOver h.isRegularOver
    (P.exists_isSection L hr d hr' d') σ σ'
  refine ⟨A, hA, fun a b hab => ?_⟩
  obtain ⟨v, hv, h3, h4⟩ := h2 a b hab
  exact h1 L (fun τ => ⟨hL.norm_sub_le τ, hL.norm_deriv_le τ⟩) hr d hr' d' h.metric_eq_one
    h.isOver.isCylindrical h.isNearTerm (by norm_num) hv h3 (by rwa [neg_neg])

/-- **Continuation maps** at near times.  One of the two maps is that of standard equations on a
slow moving cylinder. -/
theorem exists_continuation {η ρ₀ : ℝ} (hη : 0 < η) (hρ₀ : 0 < ρ₀) : ∃ ρ > 0, ∀ {s s'},
    |s - t| < ρ → |s' - t| < ρ →
    ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
      {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'},
      (P.datum s).IsSmallChange ρ q → (P.datum s').IsSmallChange ρ q' → ∀ hr d hr' d',
        let N := P.counted (hq := hq) hr d
        let N' := P.counted (hq := hq') hr' d'
        ∃ (L : TimeLine s s') (_ : L.IsSlow t ρ₀ 1) (Q : (P.line L).Family Unit)
          (h : P.IsStandard L hr d hr' d' ρ₀ 4 Q)
          (G : (N'.CriticalClass →₀ ℤ) →ₗ[ℤ] (N.CriticalClass →₀ ℤ))
          (H : Module.End ℤ (N.CriticalClass →₀ ℤ)) (H' : Module.End ℤ (N'.CriticalClass →₀ ℤ)),
          N.IsInvertibleOn N' R η ⊤ (map _ h.isOver.isCylindrical) G H ∧
            N'.IsInvertibleOn N R η ⊤ G (map _ h.isOver.isCylindrical) H' := by
  have hη' : 0 < η / 5 := by positivity
  obtain ⟨ρ₁, hρ₁, h1⟩ := exists_comp_inverse hR hη'
  obtain ⟨ρ₂, hρ₂, h2⟩ := exists_isChainMap hR hη'
  obtain ⟨ρ₃, hρ₃, h01, h02, h03⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₀ :=
    ⟨min ρ₁ (min ρ₂ ρ₀), by positivity, by simp, by simp, by simp⟩
  obtain ⟨δ, hδ, h3⟩ := P.exists_isStandard t 1 hρ₃
  obtain ⟨r, hr, h4⟩ := TimeLine.exists_isSlow t (lt_min hδ hρ₃)
  refine ⟨min r (min δ ρ₃), by positivity,
    fun {s s'} hs hs' {q q' hq hq'} hqs hqs' hr d hr' d' => ?_⟩
  have h5 : min r (min δ ρ₃) ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h6 : min r (min δ ρ₃) ≤ ρ₁ := ((min_le_right _ _).trans (min_le_right _ _)).trans h01
  have h7 : min δ ρ₃ ≤ ρ₁ := (min_le_right _ _).trans h01
  have h8 : min δ ρ₃ ≤ ρ₂ := (min_le_right _ _).trans h02
  replace hs := hs.trans_le (min_le_left _ _)
  replace hs' := hs'.trans_le (min_le_left _ _)
  obtain ⟨L, -, hL⟩ := h4 s s' hs hs'
  obtain ⟨L', -, hL'⟩ := h4 s' s hs' hs
  obtain ⟨Q, hQ⟩ := h3 L (hL.mono (min_le_left _ _)) (hqs.mono h5) (hqs'.mono h5) hr d hr' d'
  obtain ⟨Q', hQ'⟩ := h3 L' (hL'.mono (min_le_left _ _)) (hqs'.mono h5) (hqs.mono h5) hr' d' hr d
  have hF := h2 L (hL.mono h8) (hQ.mono h02)
  have hG := h2 L' (hL'.mono h8) (hQ'.mono h02)
  obtain ⟨J, hJ, hJF, -⟩ := h1 L L' (hL.mono h7) (hL'.mono h7) (hqs.mono h6) hr d hr' d'
    (hQ.mono h01) (hQ'.mono h01)
  obtain ⟨J', hJ', -, hFJ⟩ := h1 L' L (hL'.mono h7) (hL.mono h7) (hqs'.mono h6) hr' d' hr d
    (hQ'.mono h01) (hQ.mono h01)
  let N : P.data := ⟨P.counted hr d, _, _, _, hr, d, rfl⟩
  let N' : P.data := ⟨P.counted hr' d', _, _, _, hr', d', rfl⟩
  exact ⟨L, hL.mono ((min_le_right _ _).trans h03), Q, hQ.mono h03,
    hR.exists_isInvertibleOn (N := N) (N' := N') hη'.le hF hG hJ hJ' hJF hFJ (by linarith)
      fun σ σ' x hx => map_action_sub_mem_range (by simp) hQ.isOver hQ.isRegularOver
        (P.exists_isSection L hr d hr' d') σ σ' hx⟩

end DataPath

end FurtherProofs.MonopoleKnot
