/-
The caps of the stages stay spheres.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Counting
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Purge
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags

/-!
# Caps through the steps

Cuts, plates, ungluing and truncation leave the caps as they are. So a map of the darts back to
the old complex that is one to one on caps and keeps the rims and edges there carries each cap
component onto one of the old complex, and caps stay spheres.

## Main results

* `PatternedComplex.HasSphereCaps.of_map`: caps related by a map of darts.
* `PatternedComplex.HasSphereCaps.cut`, `PatternedComplex.IsPurgedBy.hasSphereCaps`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface FlagMove

variable {C C' : PatternedComplex}

/-- **Caps are carried over by a map of darts** that is one to one on caps and keeps rims and
mates there. -/
theorem HasSphereCaps.of_map (hC : C.HasSphereCaps) (hsep : C'.HasSeparateCaps)
    (f : Fin C'.size → Fin C.size) (hkind : ∀ d, C'.kind d = .cap → C.kind (f d) = .cap)
    (hinj : ∀ d e, C'.kind d = .cap → C'.kind e = .cap → f d = f e → d = e)
    (hnext : ∀ d, C'.kind d = .cap → f (C'.next d) = C.next (f d))
    (hmate : ∀ d, C'.kind d = .cap → f (C'.boundaryMate d) = C.boundaryMate (f d)) :
    C'.HasSphereCaps := by
  intro φ₀ hφ₀
  let K' := FlagMove.Component C'.endPerm C'.cornerPerm C'.matePerm φ₀
  have hcap : ∀ φ ∈ K', C'.kind φ.1.1 = .cap := fun φ hφ =>
    (hsep.kind_eq_of_flagSetoid hφ).trans hφ₀
  let F : ∀ φ : C'.BoundaryFlag, C'.kind φ.1.1 = .cap → C.BoundaryFlag := fun φ h =>
    (⟨f φ.1.1, by simp [hkind _ h]⟩, φ.2)
  set ψ₀ := F φ₀ hφ₀
  let K := FlagMove.Component C.endPerm C.cornerPerm C.matePerm ψ₀
  have hF₀ : ∀ φ h, F (C'.endPerm φ) h = C.endPerm (F φ h) := fun φ h => rfl
  have hF₁ : ∀ φ h h', F (C'.cornerPerm φ) h' = C.cornerPerm (F φ h) := by
    rintro ⟨⟨d, hd⟩, _ | _⟩ h h'
    · have hp : C'.kind (C'.next.symm d) = .cap := by
        rw [← C'.kind_next, ← next_apply, Equiv.apply_symm_apply]; exact h
      refine Prod.ext (Subtype.ext ?_) rfl
      show f (C'.next.symm d) = C.next.symm (f d)
      rw [Equiv.eq_symm_apply, ← hnext _ hp, Equiv.apply_symm_apply]
    · exact Prod.ext (Subtype.ext (hnext d h)) rfl
  have hF₂ : ∀ φ h h', F (C'.matePerm φ) h' = C.matePerm (F φ h) := fun φ h h' =>
    Prod.ext (Subtype.ext (hmate _ h)) rfl
  have hK₀ : ∀ φ ∈ K', C'.endPerm φ ∈ K' := fun φ hφ =>
    Setoid.trans' _ hφ (flagSetoid_apply₀ _ _ _ φ)
  have hK₁ : ∀ φ ∈ K', C'.cornerPerm φ ∈ K' := fun φ hφ =>
    Setoid.trans' _ hφ (flagSetoid_apply₁ _ _ _ φ)
  have hK₂ : ∀ φ ∈ K', C'.matePerm φ ∈ K' := fun φ hφ =>
    Setoid.trans' _ hφ (flagSetoid_apply₂ _ _ _ φ)
  have hmem : ∀ φ (hφ : φ ∈ K'), F φ (hcap φ hφ) ∈ K := by
    let R : Setoid C'.BoundaryFlag :=
      { r := fun φ ψ => (C'.kind φ.1.1 = .cap ↔ C'.kind ψ.1.1 = .cap) ∧ ∀ h h',
          flagSetoid C.endPerm C.cornerPerm C.matePerm (F φ h) (F ψ h')
        iseqv :=
          ⟨fun φ => ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩,
            fun e => ⟨e.1.symm, fun h h' => Setoid.symm' _ (e.2 h' h)⟩,
            fun e e' => ⟨e.1.trans e'.1, fun h h' =>
              Setoid.trans' _ (e.2 h (e.1.1 h)) (e'.2 (e.1.1 h) h')⟩⟩ }
    have hle : flagSetoid C'.endPerm C'.cornerPerm C'.matePerm ≤ R :=
      flagSetoid_le (fun φ => ⟨Iff.rfl, fun h h' => by
          rw [hF₀ φ h]; exact flagSetoid_apply₀ _ _ _ _⟩)
        (fun φ => ⟨by rw [hsep.kind_eq_of_flagSetoid (flagSetoid_apply₁ _ _ _ φ)], fun h h' => by
          rw [hF₁ φ h h']; exact flagSetoid_apply₁ _ _ _ _⟩)
        fun φ => ⟨by rw [hsep.kind_eq_of_flagSetoid (flagSetoid_apply₂ _ _ _ φ)], fun h h' => by
          rw [hF₂ φ h h']; exact flagSetoid_apply₂ _ _ _ _⟩
    exact fun φ hφ => (hle hφ).2 hφ₀ (hcap φ hφ)
  let G : K' → K := fun φ => ⟨F φ.1 (hcap φ.1 φ.2), hmem φ.1 φ.2⟩
  have hinjG : Function.Injective G := fun φ ψ e => by
    have e' := congrArg Subtype.val e
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (congrArg (fun x : C.BoundaryFlag => x.2) e' :))
    exact hinj _ _ (hcap _ φ.2) (hcap _ ψ.2) (congrArg (fun x => x.1.1) e')
  have hsurj : Function.Surjective G := by
    let R : Setoid C.BoundaryFlag :=
      Setoid.ker fun ψ => ∃ φ, ∃ hφ : φ ∈ K', F φ (hcap φ hφ) = ψ
    have invol : ∀ {r : Perm C.BoundaryFlag}, (∀ ψ, r (r ψ) = ψ) →
        (∀ φ (hφ : φ ∈ K'), ∃ φ', ∃ hφ' : φ' ∈ K', F φ' (hcap φ' hφ') = r (F φ (hcap φ hφ))) →
        ∀ ψ, R ψ (r ψ) := fun {r} hr hstep ψ => propext
      ⟨fun ⟨φ, hφ, e⟩ => e ▸ hstep φ hφ, fun ⟨φ, hφ, e⟩ => by
        have := hstep φ hφ
        rwa [e, hr] at this⟩
    have hle : flagSetoid C.endPerm C.cornerPerm C.matePerm ≤ R :=
      flagSetoid_le (invol (C.isFlagSurface_boundary).invol₀ fun φ hφ =>
        ⟨_, hK₀ φ hφ, hF₀ φ (hcap _ (hK₀ φ hφ))⟩)
        (invol (C.isFlagSurface_boundary).invol₁ fun φ hφ => ⟨_, hK₁ φ hφ,
          hF₁ φ (hcap φ hφ) (hcap _ (hK₁ φ hφ))⟩)
        (invol (C.isFlagSurface_boundary).invol₂ fun φ hφ => ⟨_, hK₂ φ hφ,
          hF₂ φ (hcap φ hφ) (hcap _ (hK₂ φ hφ))⟩)
    intro ψ
    obtain ⟨φ, hφ, e⟩ := Iff.mp (Iff.of_eq (hle ψ.2))
      ⟨φ₀, Setoid.refl' (flagSetoid C'.endPerm C'.cornerPerm C'.matePerm) φ₀, rfl⟩
    exact ⟨⟨φ, hφ⟩, Subtype.ext e⟩
  have e₀ : ∀ x, G (componentPerm₀ C'.endPerm C'.cornerPerm C'.matePerm φ₀ x) =
      componentPerm₀ C.endPerm C.cornerPerm C.matePerm ψ₀ (G x) := fun x =>
    Subtype.ext (hF₀ x.1 (hcap _ (hK₀ x.1 x.2)))
  have e₁ : ∀ x, G (componentPerm₁ C'.endPerm C'.cornerPerm C'.matePerm φ₀ x) =
      componentPerm₁ C.endPerm C.cornerPerm C.matePerm ψ₀ (G x) := fun x =>
    Subtype.ext (hF₁ x.1 (hcap _ x.2) (hcap _ (hK₁ x.1 x.2)))
  have e₂ : ∀ x, G (componentPerm₂ C'.endPerm C'.cornerPerm C'.matePerm φ₀ x) =
      componentPerm₂ C.endPerm C.cornerPerm C.matePerm ψ₀ (G x) := fun x =>
    Subtype.ext (hF₂ x.1 (hcap _ x.2) (hcap _ (hK₂ x.1 x.2)))
  let Φ : K' ≃ K := Equiv.ofBijective G ⟨hinjG, hsurj⟩
  refine Eq.trans ?_ (hC ψ₀ (hkind _ hφ₀))
  simp only [FlagSurface.eulerChar, NormalSurfaces.numCircles_congr Φ e₁ e₂,
    NormalSurfaces.numCircles_congr Φ e₀ e₂, NormalSurfaces.numCircles_congr Φ e₀ e₁]

/-- **Caps are carried over between steady complexes** by a map of darts that keeps the rims and
the edges at caps. -/
theorem HasSphereCaps.of_steady_map (hC : C.HasSphereCaps) (hs : C.HasSteadyBridges)
    (hs' : C'.HasSteadyBridges) (hsep : C'.HasSeparateCaps) (f : Fin C'.size → Fin C.size)
    (hkind : ∀ d, C'.kind d = .cap → C.kind (f d) = .cap)
    (hinj : ∀ d e, C'.kind d = .cap → C'.kind e = .cap → f d = f e → d = e)
    (hnext : ∀ d, C'.kind d = .cap → f (C'.next d) = C.next (f d))
    (hflip : ∀ d, C'.kind d = .cap → f (C'.flip d) = C.flip (f d) ∧
      C.kind (C.flip (f d)) = C'.kind (C'.flip d))
    (hglue : ∀ d, C'.kind d = .cap → C'.kind (C'.flip d) = .glued →
      f (C'.flip (C'.glue (C'.flip d))) = C.flip (C.glue (C.flip (f d)))) :
    C'.HasSphereCaps := by
  refine hC.of_map hsep f hkind hinj hnext fun d hd => ?_
  have h₁ : C'.kind d ≠ .glued := by simp [hd]
  have h₂ : C.kind (f d) ≠ .glued := by simp [hkind d hd]
  obtain ⟨e, he⟩ := hflip d hd
  by_cases hf : C'.kind (C'.flip d) = .glued
  · rw [hs'.boundaryMate_eq_flip_glue_flip h₁ hf,
      hs.boundaryMate_eq_flip_glue_flip h₂ (he.trans hf)]
    exact hglue d hd hf
  · rw [boundaryMate_eq_flip h₁ hf, boundaryMate_eq_flip h₂ (he.trans_ne hf)]
    exact e

/-- **Cutting keeps the caps spheres.** -/
theorem HasSphereCaps.cut (hC : C.HasSphereCaps) (hs : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps) (P : C.Pattern) : (C.cut P).HasSphereCaps := by
  let f : Fin (C.cut P).size → Fin C.size := fun d => P.origin ((cutEquiv P).symm d)
  have hf : ∀ u, f (cutEquiv P u) = P.origin u := fun u => by simp [f]
  have hseg : ∀ d, (C.cut P).kind d = .cap → ∃ x : Place P.count,
      d = cutEquiv P (.seg x) ∧ C.kind x.1 = .cap ∧ P.count x.1 = 0 := fun d hd => by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [cut_kind] at hd
    rcases u with x | p | p
    · exact ⟨x, rfl, hd, P.count_eq_zero_of_cap _ hd⟩
    · exact absurd hd (P.kind_ne_cap p)
    · exact RegionKind.noConfusion (hd : RegionKind.lake = RegionKind.cap)
  refine hC.of_steady_map hs (hs.cut P) (hsep.cut hs P) f (fun d hd => ?_) (fun d e hd he h => ?_)
    (fun d hd => ?_) (fun d hd => ?_) fun d hd hk => ?_
  · obtain ⟨x, rfl, hx, -⟩ := hseg d hd
    rw [hf]
    exact hx
  · obtain ⟨x, rfl, -, hx⟩ := hseg d hd
    obtain ⟨y, rfl, -, hy⟩ := hseg e he
    rw [hf, hf] at h
    refine congrArg (fun z => cutEquiv P (.seg z)) (Place.ext_val h ?_)
    have := x.2.2
    have := y.2.2
    omega
  · obtain ⟨x, rfl, -, hx⟩ := hseg d hd
    have := x.2.2
    rw [cut_next, hf, hf, Pattern.cutNext, dif_neg (by omega)]
    rfl
  · obtain ⟨x, rfl, -, -⟩ := hseg d hd
    rw [cut_flip, hf, hf, cut_kind]
    exact ⟨rfl, rfl⟩
  · obtain ⟨x, rfl, -, -⟩ := hseg d hd
    rw [cut_flip, cut_kind] at hk
    have hk' : C.kind (C.flip x.1) = .glued := hk
    rw [cut_flip, cut_glue, cut_flip, hf, hf]
    simp only [Pattern.cutFlip, Pattern.cutGlue, if_pos hk']
    rfl

/-- **The seamed truncation of an opened stage keeps the caps spheres**, when its darts are those
of a stage and the caps have the same neighbours there. -/
theorem HasSphereCaps.truncateSeamed {R : PatternedComplex} (hC : C.HasSphereCaps)
    (hs : C.HasSteadyBridges) (hE : R.IsTruncatable R.openBridge) (hO : R.IsOpenedStage)
    (g : Fin R.size → Fin C.size) (hinj : Function.Injective g)
    (hflip : ∀ x, g (R.flip x) = C.flip (g x)) (hnext : ∀ x, g (R.next x) = C.next (g x))
    (hcap : ∀ x, R.kind x = .cap → C.kind (g x) = .cap ∧
      C.kind (C.flip (g x)) = R.kind (R.flip x) ∧
        g (R.glue (R.flip x)) = C.glue (g (R.flip x))) :
    (R.truncateSeamed hE).HasSphereCaps := by
  let f : Fin (R.truncateSeamed hE).size → Fin C.size := fun d =>
    g (truncOrigin ((truncEquiv R.openBridge).symm d))
  have hold : ∀ d, (R.truncateSeamed hE).kind d = .cap → ∃ x : Fin R.size,
      d = truncEquiv R.openBridge (.old x) ∧ R.kind x = .cap ∧ ¬ R.openBridge x = true :=
    fun d hd => by
    obtain ⟨u, rfl⟩ := (truncEquiv R.openBridge).surjective d
    rw [truncateSeamed_kind] at hd
    rcases u with x | e | e | e
    · refine ⟨x, rfl, hd, fun h => ?_⟩
      have := hE.kind x h
      rw [show R.kind x = .cap from hd] at this
      exact RegionKind.noConfusion this
    · exact RegionKind.noConfusion (hd : RegionKind.lake = RegionKind.cap)
    · exact RegionKind.noConfusion (hd : RegionKind.lake = RegionKind.cap)
    · have := hO.kind_third e.1 e.2
      rw [show truncKind (.back e) = R.kind (R.rot (R.rot e.1)) from rfl, this] at hd
      exact RegionKind.noConfusion hd
  have hf : ∀ u, f (truncEquiv R.openBridge u) = g (truncOrigin u) := fun u => by simp [f]
  have hsteady := hO.hasSteadyBridges_truncateSeamed hE
  refine hC.of_steady_map hs hsteady
    (hsteady.hasSeparateCaps fun d => hO.kind_flip_truncateSeamed hE) f (fun d hd => ?_)
    (fun d e hd he h => ?_) (fun d hd => ?_) (fun d hd => ?_) fun d hd hk => ?_
  · obtain ⟨x, rfl, hx, -⟩ := hold d hd
    rw [hf]
    exact (hcap x hx).1
  · obtain ⟨x, rfl, -⟩ := hold d hd
    obtain ⟨y, rfl, -⟩ := hold e he
    rw [hf, hf] at h
    exact congrArg (fun z => truncEquiv R.openBridge (.old z)) (hinj h)
  · obtain ⟨x, rfl, hx, -⟩ := hold d hd
    rw [truncateSeamed_next, hf, hf]
    by_cases h : R.openBridge (R.rot (R.next x)) = true
    · have h3 := hO.kind_third _ h
      rw [R.rot_rot_rot, next_apply, R.kind_next, hx] at h3
      exact RegionKind.noConfusion h3
    · rw [show truncNext hE (.old x) = .old (R.next x) from dif_neg h]
      exact hnext x
  · obtain ⟨x, rfl, hx, hxE⟩ := hold d hd
    rw [truncateSeamed_flip, hf, hf, truncateSeamed_kind,
      show truncFlip (.old x) = .old (R.flip x) from dif_neg hxE]
    exact ⟨hflip x, (hcap x hx).2.1⟩
  · obtain ⟨x, rfl, hx, hxE⟩ := hold d hd
    have e₁ : truncFlip (.old x) = .old (R.flip x) := dif_neg hxE
    have hxE' : ¬ R.openBridge (R.flip x) = true := by rwa [hE.flip]
    have e₂ : truncFlip (.old (R.flip x)) = (.old x : R.TruncDart R.openBridge) := by
      rw [truncFlip, dif_neg hxE', R.flip_flip]
    rw [truncateSeamed_flip, e₁] at hk ⊢
    have hs' := hsteady _ hk
    simp only [truncateSeamed_flip, truncateSeamed_glue, truncateSeamed_kind, e₂] at hs' ⊢
    rw [show truncGlue (.old (R.flip x)) =
        (.old (R.glue (R.flip x)) : R.TruncDart R.openBridge) from rfl] at hs' ⊢
    have hg : ¬ R.openBridge (R.glue (R.flip x)) = true := fun h => by
      simp [truncFlip, h, truncKind, hx] at hs'
    rw [show truncFlip (.old (R.glue (R.flip x))) = .old (R.flip (R.glue (R.flip x)))
      from dif_neg hg, hf, hf]
    simp only [truncOrigin]
    rw [hflip, (hcap x hx).2.2, hflip]

/-- **Ungluing, restricting and truncating keep the caps spheres.** -/
theorem HasSphereCaps.truncateSeamed_restrict_unglue (hC : C.HasSphereCaps)
    (hs : C.HasSteadyBridges) {W : Finset (Fin C.size)} (hW : C.IsUngluable W)
    (hcap : ∀ d ∈ W, C.kind (C.flip d) ≠ .cap) {L : List (Fin C.size)}
    (hL : (C.unglue hW).IsClosedList L)
    (hE : ((C.unglue hW).restrict L hL).IsTruncatable ((C.unglue hW).restrict L hL).openBridge)
    (hO : ((C.unglue hW).restrict L hL).IsOpenedStage) :
    (((C.unglue hW).restrict L hL).truncateSeamed hE).HasSphereCaps := by
  refine hC.truncateSeamed hs hE hO L.get hL.get_injective (get_restrict_flip hL) hL.get_next
    fun (x : Fin L.length) hx => ?_
  change C.unglueKind W (L.get x) = .cap at hx
  have hxW : L.get x ∉ W := fun h => by
    rw [unglueKind, if_pos h] at hx
    exact RegionKind.noConfusion hx
  have hx' : C.kind (L.get x) = .cap := by rwa [unglueKind, if_neg hxW] at hx
  have hfW : C.flip (L.get x) ∉ W := fun h => hcap _ h (by rw [C.flip_flip]; exact hx')
  have hfl : L.get (((C.unglue hW).restrict L hL).flip x) = C.flip (L.get x) :=
    get_restrict_flip hL x
  refine ⟨hx', ?_, ?_⟩
  · change _ = C.unglueKind W (L.get (((C.unglue hW).restrict L hL).flip x))
    rw [hfl, unglueKind, if_neg hfW]
  · refine (get_restrict_glue hL _).trans ?_
    exact (glue_unglue hW _).trans (if_neg fun h => hfW (hfl ▸ h))

/-- **Plates keep the caps spheres.** -/
theorem HasSphereCaps.plated (hC : C.HasSphereCaps) (hs : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps) {D : C.PlateData} (hD : D.IsFitting) :
    (C.plated D).HasSphereCaps := by
  intro φ hφ
  have hold : ∀ d, (C.plated D).kind d = .cap →
      ∃ x : D.kept, d = D.dartNumber (.old x) ∧ C.kind x.1 = .cap := fun d hd => by
    obtain ⟨u, rfl⟩ := D.dartNumber.surjective d
    rw [PlateData.plated_kind_apply] at hd
    rcases u with x | ⟨i, j⟩ | ⟨i, b⟩
    · exact ⟨x, rfl, hd⟩
    · simp only [PlateData.plateKind] at hd
      split_ifs at hd
    · exact RegionKind.noConfusion (hd : RegionKind.lake = RegionKind.cap)
  obtain ⟨x₀, -, -⟩ := hold _ hφ
  let g : D.PlateDart → Fin C.size := fun u => match u with
    | .old x => x.1
    | _ => x₀.1
  let f : Fin (C.plated D).size → Fin C.size := fun d => g (D.dartNumber.symm d)
  have hf : ∀ u, f (D.dartNumber u) = g u := fun u => by simp [f]
  refine hC.of_steady_map hs (hD.hasSteadyBridges_plated hs) (hD.hasSeparateCaps_plated hs hsep)
    f (fun d hd => ?_) (fun d e hd he h => ?_) (fun d hd => ?_) (fun d hd => ?_)
    (fun d hd hk => ?_) φ hφ
  · obtain ⟨x, rfl, hx⟩ := hold d hd
    rw [hf]
    exact hx
  · obtain ⟨x, rfl, -⟩ := hold d hd
    obtain ⟨y, rfl, -⟩ := hold e he
    rw [hf, hf] at h
    exact congrArg (fun z => D.dartNumber (.old z)) (Subtype.ext h)
  · obtain ⟨x, rfl, -⟩ := hold d hd
    rw [PlateData.plated_next_apply, hf, hf]
    rfl
  · obtain ⟨x, rfl, -⟩ := hold d hd
    rw [PlateData.plated_flip_apply, hf, hf, PlateData.plated_kind_apply]
    exact ⟨rfl, rfl⟩
  · obtain ⟨⟨x, hxk⟩, rfl, hx⟩ := hold d hd
    have hs' := hD.hasSteadyBridges_plated hs
      ((C.plated D).flip (D.dartNumber (.old ⟨x, hxk⟩))) hk
    rw [(C.plated D).flip_flip, hd] at hs'
    simp only [PlateData.plated_flip_apply, PlateData.plated_glue_apply] at hs' ⊢
    rw [PlateData.plated_kind_apply] at hs'
    by_cases hc : ∃ y, D.IsCorner y (C.flip x)
    · exfalso
      obtain ⟨⟨i, j⟩, hy⟩ := hc
      rw [show D.plateFlip (.old ⟨x, hxk⟩) = .old ⟨C.flip x, hy.mem⟩ from rfl,
        D.plateGlue_corner hy] at hs'
      fin_cases j <;> simp [PlateData.plateFlip, PlateData.plateKind] at hs' <;>
        split_ifs at hs'
    · rw [show D.plateFlip (.old ⟨x, hxk⟩) = .old ⟨C.flip x, D.flip_mem _ hxk⟩ from rfl,
        D.plateGlue_old _ hc, hf, hf]
      rfl

/-- **A purge keeps the caps spheres.** -/
theorem IsPurgedBy.hasSphereCaps {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (h : C.IsPurgedBy V rs C') (hsph : C.IsSpherical)
    (hc : C.IsVertexCapped) (hb : C.IsBridgeless) (hs : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hm : C.HasClosedMarks) (hV : ∀ d ∈ V, C.kind d ≠ .cap)
    (hfit : ∀ D : C.PlateData, D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs) →
      D.IsFitting ∧ ∀ i, D.succ i ≠ i)
    (hcaps : C.HasSphereCaps) : C'.HasSphereCaps := by
  obtain ⟨D, W, hW, L, hL, hE, hD, hs', hcap, hO, rfl⟩ :=
    h.exists_openedStage hsph hc hb hs hsep hseam hm hV hfit
  exact (hcaps.plated hs hsep hD).truncateSeamed_restrict_unglue hs' hW hcap hL hE hO

end NormalSurfaces.Knottedness.PatternedComplex
