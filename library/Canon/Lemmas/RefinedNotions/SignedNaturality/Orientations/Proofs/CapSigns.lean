/-
The two caps of a slide have the same sign.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.EqualLenses
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.FramePairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Proofs.SlideCaps

/-!
# Signs of the caps of a slide

At the beginning of the turns of a flat pair the frames of the two tori are multiples of the
velocities of the circles along the discs in both caps, and the angles at the ends are the same.  So
the two caps have the same sign.

## Main results

* `RefinedNotions.polygonSign_cap_eq`: the signs.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open HeegaardFloer.CurveFamily FloerAnalysis.IndexBridge
open FloerAnalysis.Orientation FloerAnalysis.NiceModel FarFloer FarFloer.Based FarFloer.Signs
open FloerTheory.TwistedInfinity (TamedSystem)
open RefinedNotions.SignedNaturality
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

section Turns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} {κ ς : Fin d} (T : SlideTurns a b κ ς)

/-- At the beginning of the turns the frame below is a multiple of the velocities. -/
theorem torusFrame_lowerMatrix_zero (σ : Fin d → Circle) (v : Fin d → ℂ) :
    torusFrame a σ (T.lowerMatrix 0 σ) v =
      torusVector SymmetricProductSpace.mk a σ fun k => Real.exp (T.lower k (σ k)) * v k := by
  rw [torusFrame_apply]
  congr 1
  funext k
  rw [SlideTurns.lowerMatrix, diagonal_mul_planeTurn_mulVec T.ne]
  split_ifs with h h'
  · subst h
    simp
  · subst h'
    simp
  · rfl

/-- At the beginning of the turns the frame above is a multiple of the velocities of the circles in
their order or with two of them exchanged. -/
theorem torusFrame_upperMatrix_zero (s : Bool) {σ : Fin d → Circle}
    (h : T.exchange (σ (capPerm κ ς s ς)) = if s then 1 else 0) (v : Fin d → ℂ) :
    torusFrame b (σ ∘ capPerm κ ς s) (T.upperMatrix 0 (σ ∘ capPerm κ ς s)) v =
      torusVector SymmetricProductSpace.mk (b ∘ capPerm κ ς s) σ fun k =>
        ((if s ∧ k = ς then -1 else 1) * Real.exp (T.upper (capPerm κ ς s k) (σ k)) : ℝ) * v k := by
  have hπ := capPerm_apply_self κ ς s
  set ν : Fin d → ℝ := fun k =>
    (if s ∧ k = ς then -1 else 1) * Real.exp (T.upper (capPerm κ ς s k) (σ k)) with hν
  have h1 : (fun k => (ν k : ℂ) * v k) =
      ((Matrix.diagonal ν).map fun r : ℝ => (r : ℂ)).mulVec v := by
    funext k
    simp [Matrix.diagonal_map, Matrix.mulVec_diagonal]
  rw [h1, ← torusFrame_apply]
  refine (torusFrame_eq_of_perm (ρ := capPerm κ ς s) (funext fun k => ?_) fun k => ?_).symm
  · simp [hπ]
  · have hb : (b ∘ capPerm κ ς s) (capPerm κ ς s k) = b k := congrArg b (hπ k)
    rw [← h1, hb, SlideTurns.upperMatrix, diagonal_mul_planeTurn_mulVec T.ne]
    refine congrArg (· * velocity (b k) (σ (capPerm κ ς s k))) ?_
    simp only [comp_apply, h, hν, hπ]
    rcases eq_or_ne k κ with rfl | hk
    · cases s <;> simp [capPerm, T.ne]
    · rcases eq_or_ne k ς with rfl | hk'
      · cases s <;> simp [capPerm, hk, T.ne]
      · cases s <;> simp [capPerm, hk, hk', Equiv.swap_apply_of_ne_of_ne hk hk']

end Turns

/-- The directions of the circles below are opposite to their velocities. -/
theorem direction_eq_of_im {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {a b : Fin d → Circle → S} {κ ς : Fin d} {ρ : ℝ} {χ : OpenPartialHomeomorph S ℂ}
    {T : SlideTurns a b κ ς} (hT : T.IsFlat ρ χ) {k : Fin d} (hk : k = κ ∨ k = ς) {s : Circle}
    (hs : a k s ∈ χ.symm '' flatWindow ρ) :
    (0 < (chartVelocity χ (a k) s).im → T.direction k s = -1) ∧
      ((chartVelocity χ (a k) s).im < 0 → T.direction k s = 1) := by
  have h := congrArg Complex.im (hT.exp_lower_mul k s hk hs)
  simp only [Complex.im_ofReal_mul, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re] at h
  have h' := Real.exp_pos (T.lower k s)
  rcases hT.eq_one_or k s hk hs with h1 | h1 <;> rw [h1] at h ⊢ <;>
    constructor <;> intro h2 <;> nlinarith

section Caps

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K} {e δ ρ : ℝ}
  {E : ℂ → ℂ} {χ : OpenPartialHomeomorph D.Surface ℂ} {a : Fin D.d → Circle → D.Surface}
  {T : SlideTurns a D.upper B.kept B.slid}
  {R : NiceRealisation (toBasedDiagram D) {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid}}
  (he : B.shape.IsPictureSmall e (frameMargin B))
  (hR : NiceRealisation.IsFramed (D := toBasedDiagram D) B e R) (hE : IsFlatFrame B e δ E χ)
  (hδ : 0 < δ) (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (ha : IsSmoothFamily a)
  (hal : range ∘ a = range ∘ D.lower) (hp : IsFlatPair a D.upper B.kept B.slid δ χ)
  (hT : T.IsFlat ρ χ) (hup : ∀ s, a B.slid s ∈ χ.symm '' flatWindow ρ → (χ (a B.slid s)).re = 0 →
    0 < (chartVelocity χ (a B.slid) s).im)
include he hR hE hδ hρ hρδ ha hal hp hT hup

/-- The angles at the ends of the caps. -/
theorem exists_angle_cap (r : {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) :
    ∃ c : Fin D.d → ℝ, ∀ s b, T.angle (R.generator (capGen s b, r)).1 =
      update c B.slid ((if s = b then -1 else 1) * (π / 2)) := by
  -- the points of the generators on the circles
  have hlow : ∀ s b k, a k (torusParam a (R.generator (capGen s b, r)).1 k) =
      R.tuple (capGen s b, r) k := fun s b k => by
    refine apply_torusParam_of_mem ha.1 (i := k) (fun l _ => ?_)
      ((congrArg torus hal).ge (R.generator (capGen s b, r)).2.1) k
    have h := R.lower_mem (crossingAt (capGen s b, r) (R.idx.symm l))
    rw [lowerIndex_crossingAt, Equiv.apply_symm_apply] at h
    exact (congrFun hal l).ge h
  have hupp : ∀ s b k, D.upper k (torusParam D.upper (R.generator (capGen s b, r)).1 k) =
      R.tuple (capGen s b, r) (capPerm B.kept B.slid s k) := fun s b k => by
    have hx : (R.generator (capGen s b, r)).1 =
        SymmetricProductSpace.mk (R.tuple (capGen s b, r) ∘ capPerm B.kept B.slid s) :=
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨capPerm B.kept B.slid s, rfl⟩
    have hxT := (R.generator (capGen s b, r)).2.2
    rw [hx] at hxT ⊢
    refine apply_torusParam_of_mem D.isCurveFamily_upper (i := k) (fun l _ => ?_) hxT k
    have h := tuple_mem_upper hR s b r (capPerm B.kept B.slid s l)
    rwa [capPerm_apply_self] at h
  have hne := B.kept_ne
  have hcorner : ∀ c : Kind × Bool, (R.table.crossing (.inl c) : D.Surface) ∈
      χ.symm '' flatWindow ρ ∧ χ (R.table.crossing (.inl c)) = flatCorner c := fun c => by
    rw [hE.crossing_eq hδ hR he]
    exact ⟨⟨_, flatCorner_mem hρ c, rfl⟩, χ.right_inv (hp.subset_target (flatCorner_mem hδ c))⟩
  have hkept : ∀ s b, a B.kept (torusParam a (R.generator (capGen s b, r)).1 B.kept) ∈
      χ.symm '' flatWindow ρ ∧
        (χ (a B.kept (torusParam a (R.generator (capGen s b, r)).1 B.kept))).re = 1 := fun s b => by
    rw [hlow, (tuple_capGen_core hR s b r).1, (hcorner _).2]
    refine ⟨(hcorner _).1, ?_⟩
    cases s <;> simp [flatCorner]
  have hold : ∀ s b, a B.slid (torusParam a (R.generator (capGen s b, r)).1 B.slid) ∈
      χ.symm '' flatWindow ρ ∧
        (χ (a B.slid (torusParam a (R.generator (capGen s b, r)).1 B.slid))).re =
          if b then 2 else 0 := fun s b => by
    rw [hlow, (tuple_capGen_core hR s b r).2, (hcorner _).2]
    refine ⟨(hcorner _).1, ?_⟩
    cases s <;> simp [flatCorner]
  have hmono : χ.symm '' flatWindow ρ ⊆ χ.symm '' flatWindow δ := image_mono (flatWindow_mono hρδ)
  refine ⟨T.angle (R.generator (capGen false false, r)).1, fun s b => funext fun k => ?_⟩
  rcases eq_or_ne k B.slid with rfl | hk
  · have hex : T.exchange (torusParam D.upper (R.generator (capGen s b, r)).1 B.slid) =
        if s then 1 else 0 := by
      cases s
      · exact T.exchange_old _ _ ((hlow false b B.slid).trans (hupp false b B.slid).symm)
      · exact T.exchange_kept _ _ ((hlow true b B.kept).trans (by
          rw [hupp true b B.slid]
          exact congrArg _ (Equiv.swap_apply_right _ _).symm))
    have hdir : T.direction B.slid (torusParam a (R.generator (capGen s b, r)).1 B.slid) =
        if b then 1 else -1 := by
      have h0 := hup _ (hold s false).1 (hold s false).2
      have h := direction_eq_of_im hT (.inr rfl) (hold s b).1
      cases b
      · exact h.1 h0
      · exact h.2 ((pos_iff_neg_of_mul_neg (hp.old_turn _ _ (hmono (hold s false).1)
          (hmono (hold s true).1) (hold s false).2 (hold s true).2)).1 h0)
    rw [update_self, SlideTurns.angle, if_neg hne.symm, if_pos rfl, hex, hdir]
    cases s <;> cases b <;> norm_num
  · rw [update_of_ne hk]
    rcases eq_or_ne k B.kept with rfl | hk'
    · rw [SlideTurns.angle, SlideTurns.angle, if_pos rfl, if_pos rfl]
      refine congrArg (· * (π / 2)) ?_
      have h := hp.kept_turn _ _ (hmono (hkept s b).1) (hmono (hkept false false).1) (hkept s b).2
        (hkept false false).2
      have h1 := direction_eq_of_im hT (.inl rfl) (hkept s b).1
      have h2 := direction_eq_of_im hT (.inl rfl) (hkept false false).1
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h3 | h3
      exacts [(h1.1 h3.1).trans (h2.1 h3.2).symm, (h1.2 h3.1).trans (h2.2 h3.2).symm]
    · have hfix := tuple_eq_of_ne hR (capGen s b) (capGen false false) r hk' hk
      have h1 := ha.1.injective k ((hlow s b k).trans (hfix.trans (hlow false false k).symm))
      have h2 := D.isCurveFamily_upper.injective k ((hupp s b k).trans (Eq.trans (by
        cases s
        exacts [hfix, (congrArg _ (Equiv.swap_apply_of_ne_of_ne hk' hk)).trans hfix])
          (hupp false false k).symm))
      rw [SlideTurns.angle, SlideTurns.angle, if_neg hk', if_neg hk, if_neg hk', if_neg hk, h1, h2]

variable {F : FramedTori (d := D.d) (torus (range ∘ D.lower)) (torus (range ∘ D.upper))}
  (hα : ∀ σ v, F.frameα (SymmetricProductSpace.mk fun k => a k (σ k)) v =
    torusFrame a σ (T.lowerMatrix 0 σ) v)
  (hβ : ∀ σ v, F.frameβ (SymmetricProductSpace.mk fun k => D.upper k (σ k)) v =
    torusFrame D.upper σ (T.upperMatrix 0 σ) v)
include hα hβ

omit hρ hp hup in
/-- The caps are lenses along whose edges the frames point. -/
theorem exists_isFramedLens_cap (s : Bool)
    (r : {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) : ∃ θ θ',
      IsFramedLens F a (D.upper ∘ capPerm B.kept B.slid s) B.slid
        (update (fun k => {R.tuple (capGen s s, r) k}) B.slid (B.chart '' oldCap B.shape e s))
        (R.generator (capGen s s, r)).1 (R.generator (capGen s !s, r)).1 θ θ' := by
  obtain ⟨θ, hlt, hlt', hθ, harc⟩ := exists_capArc hR he s r
  have hup : torus (range ∘ (D.upper ∘ capPerm B.kept B.slid s)) = torus (range ∘ D.upper) :=
    torus_comp_perm (range ∘ D.upper) _
  have hbc : IsCurveFamily (D.upper ∘ capPerm B.kept B.slid s) :=
    isCurveFamily_comp_perm D.isCurveFamily_upper _
  have hbox := isLensBox_cap (N := toBasedDiagram D) hR he ha.1 hal s r
  have hpar : ∀ b, torusParam (D.upper ∘ capPerm B.kept B.slid s) (R.generator (capGen s b, r)).1
      B.slid = Circle.exp (θ b) := fun b => hbc.injective B.slid <|
    (apply_torusParam_of_mem hbc (i := B.slid) (fun k _ => tuple_mem_upper hR s b r k)
      (hup.ge (R.generator (capGen s b, r)).2.2) B.slid).trans (hθ b).symm
  refine ⟨θ s, θ !s, hbox, congrArg torus hal, hup, ha.1, hbc, fun k => D.contMDiff_upper _,
    generator_mem_cap hR s s r, generator_mem_cap hR s (!s) r,
    ⟨fun k t => Real.exp (T.lower k t),
      fun σ _ v => (hα σ v).trans (torusFrame_lowerMatrix_zero T σ v)⟩,
    ⟨fun k t => (if s ∧ k = B.slid then -1 else 1) *
      Real.exp (T.upper (capPerm B.kept B.slid s k) t), fun t _ => ?_, fun σ hσ v => ?_⟩,
    hpar s, hpar !s, fun t ht => ?_, ?_⟩
  · have h := Real.exp_pos (T.upper (capPerm B.kept B.slid s B.slid) t)
    cases s <;> simp <;> nlinarith
  · have hx : (SymmetricProductSpace.mk fun k => D.upper (capPerm B.kept B.slid s k) (σ k)) =
        SymmetricProductSpace.mk fun k => D.upper k ((σ ∘ capPerm B.kept B.slid s) k) :=
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨capPerm B.kept B.slid s, funext fun k => by
        simp [capPerm_apply_self]⟩
    refine (congrArg (F.frameβ · v) hx).trans ((hβ _ v).trans
      (torusFrame_upperMatrix_zero T s ?_ v))
    cases s
    · refine hT.exchange_eq_zero _ fun ⟨z, ⟨hz, hz0, hz2⟩, h⟩ => ?_
      have hz' := flatWindow_mono hρδ hz
      have hσ' := hσ B.slid
      rw [update_self] at hσ'
      obtain ⟨w, hw, hw'⟩ := hσ'
      have h1 := B.isDisc.injOn (B.window_subset (thickened_subset_window B
        (oldCap_subset he false hw))) (B.window_subset (thickened_subset_window B
          (hE.isFlatRing.mapsTo hz'))) (hw'.trans (h.symm.trans (hE.symm_apply hz')))
      exact ((hE.isFlatRing.signs hδ hz').2.1 hz0 hz2).not_ge (h1 ▸ hw.1)
    · obtain ⟨t, ht⟩ := hbox.subset_lower _ B.kept_ne (hσ B.kept)
      have h1 : capPerm B.kept B.slid true B.slid = B.kept := Equiv.swap_apply_right _ _
      have h2 : capPerm B.kept B.slid true B.kept = B.slid := Equiv.swap_apply_left _ _
      rw [h1]
      exact T.exchange_kept t _ (by rw [ht, comp_apply, h2])
  · rw [update_self] at ht
    have h := harc ht
    cases s
    · rwa [← uIcc_of_le hlt.le] at h
    · rwa [← uIcc_of_ge hlt.le] at h
  · cases s <;> rw [abs_lt] <;> constructor <;> simp <;> linarith

/-- **The two caps of a slide have the same sign** for the frames at the beginning of the turns. -/
theorem polygonSign_cap_eq (hF : F.ExtendsLocally) (hang : F.angle = T.angle)
    {sgn : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d} (hsys : IsSignSystem sgn)
    (hins : IsNormalised sgn) (A : FloerAnalysis.AnalyticData D)
    (ht : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J})
    (r : {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) :
    Sutured.polygonSign (toBasedData A)
        (restrictPaths (orientationOfSigns hsys hins hF fun _ h => h) ht)
        (R.generator (capGen true true, r)) (R.generator (capGen true false, r))
        (R.table.spread (ofCoeff (capCoeff true, 0))) =
      Sutured.polygonSign (toBasedData A)
        (restrictPaths (orientationOfSigns hsys hins hF fun _ h => h) ht)
        (R.generator (capGen false false, r)) (R.generator (capGen false true, r))
        (R.table.spread (ofCoeff (capCoeff false, 0))) := by
  obtain ⟨c, hc⟩ := exists_angle_cap he hR hE hδ hρ hρδ ha hal hp hT hup r
  choose ψ u hu hC using fun s => exists_hasDiskSign_cap he hR A
    (orientationOfSigns hsys hins hF fun _ h => h) ht s r
  choose θ θ' hθ using fun s => exists_isFramedLens_cap he hR hE hδ hρδ ha hal hT hα hβ s r
  have hO : ∀ s, ∀ v ∈ {v | IsTranslate (u s) v}, ∀ z, v z ∈ boxSet _ := fun s v hv z => by
    obtain ⟨t, -, rfl⟩ := IsTranslate.exists_eq_comp_diskTranslation hv
    exact hC s _
  have hsum : ∀ v : ℝ, ∑ k, ⌊update c B.slid v k / π⌋ =
      ⌊v / π⌋ + ∑ k ∈ Finset.univ \ {B.slid}, ⌊c k / π⌋ := fun v => by
    rw [← Finset.sum_update_of_mem (Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun k _ => apply_update (fun _ t => ⌊t / π⌋) c B.slid v k
  refine (hθ false).eq_sign (hθ true) ?_ ?_ (fun j hj => ?_) ?_ hsys hins hF (hu false) (hu true)
    (hO false) (hO true)
  · simp [hang, hc]
  · simp [hang, hc]
  · simp [hang, hc, hj]
  · have h : ∀ t : ℝ, t * (π / 2) / π = t / 2 := fun t => by field_simp
    rw [hang, hc, hc, hsum, hsum, add_sub_add_right_eq_sub, h, h]
    norm_num

end Caps

end RefinedNotions
