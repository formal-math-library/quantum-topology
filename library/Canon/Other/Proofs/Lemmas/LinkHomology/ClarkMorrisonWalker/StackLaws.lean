import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Regluing
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Composition

/-!
# The laws of stacking

Stacking respects homeomorphisms, is associative, and has the product surfaces as units, all up to
homeomorphism relative to the boundary.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum ComponentData

variable {S T U V : DisorientedSmoothing}

namespace DisorientedSurface

/-- After renaming, an atom with one preimage lies on as many pieces as that preimage. -/
theorem countP_map_of_iff {A A' : Type*} [DecidableEq A] [DecidableEq A'] (φ : A → A') {c : A'}
    {d : A} (h : ∀ x, φ x = c ↔ x = d) (F : Multiset (ComponentData A)) :
    (F.map (ComponentData.map φ)).countP (fun p => c ∈ p.boundary) =
      F.countP (fun p => d ∈ p.boundary) := by
  rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  exact Multiset.countP_congr rfl fun p _ => propext (by simp [h])

/-- After renaming, an atom without preimage lies on no piece. -/
theorem countP_map_eq_zero {A A' : Type*} [DecidableEq A'] (φ : A → A') {c : A'}
    (h : ∀ x, φ x ≠ c) (F : Multiset (ComponentData A)) :
    (F.map (ComponentData.map φ)).countP (fun p => c ∈ p.boundary) = 0 := by
  simp [Multiset.countP_eq_zero, h]

/-- Stacking respects homeomorphism. -/
theorem IsHomeomorphic.stack {f f' : DisorientedSurface S T} {g g' : DisorientedSurface T U}
    (hf : f.IsHomeomorphic f') (hg : g.IsHomeomorphic g') :
    (f.stack g).IsHomeomorphic (f'.stack g') := by
  classical
  obtain ⟨a, ha, hfr⟩ := hf
  obtain ⟨b, hb, hgr⟩ := hg
  let e : f.StackedSeam g ≃ f'.StackedSeam g' :=
    Quot.congr (a.sumCongr b) fun x y => by
      constructor
      · rintro ⟨m, rfl, rfl⟩
        exact ⟨m, by simp [ha], by simp [hb]⟩
      · rintro ⟨m, hx, hy⟩
        exact ⟨m, (a.sumCongr b).injective (hx.trans (by simp [ha])),
          (a.sumCongr b).injective (hy.trans (by simp [hb]))⟩
  have hl : ∀ z, e (Quot.mk _ (inl z)) = Quot.mk _ (inl (a z)) := fun _ => rfl
  have hr : ∀ z, e (Quot.mk _ (inr z)) = Quot.mk _ (inr (b z)) := fun _ => rfl
  refine ⟨e, ?_, ?_⟩
  · rintro (m | m)
    · exact (hl _).trans (congrArg (fun z => Quot.mk _ (inl z)) (ha (inl m)))
    · exact (hr _).trans (congrArg (fun z => Quot.mk _ (inr z)) (hb (inr m)))
  let Ψ : f.StackAtom g → f'.StackAtom g' := Sum.map id (Sum.map id (Sum.map id (Prod.map e id)))
  have hΨ : Function.Injective Ψ :=
    Function.injective_id.sumMap (Function.injective_id.sumMap
      (Function.injective_id.sumMap (e.injective.prodMap Function.injective_id)))
  have hlo : Ψ ∘ lowerAtom f g = lowerAtom f' g' ∘ renameSeams a := by
    funext x; rcases x with x | x | ⟨z, c⟩ <;> rfl
  have hup : Ψ ∘ upperAtom f g = upperAtom f' g' ∘ renameSeams b := by
    funext x; rcases x with x | x | ⟨z, c⟩ <;> rfl
  have hpieces : stackPieces f' g' = (stackPieces f g).map (ComponentData.map Ψ) := by
    simp only [stackPieces, ← hfr, ← hgr, Multiset.map_add, Multiset.map_map, Function.comp_def,
      ComponentData.map_map]
    exact congrArg₂ (· + ·)
      (Multiset.map_congr rfl fun p _ => congrArg (fun k => ComponentData.map k p) hlo.symm)
      (Multiset.map_congr rfl fun p _ => congrArg (fun k => ComponentData.map k p) hup.symm)
  show (stackedRegions f g).map (ComponentData.map (renameSeams ⇑e)) = stackedRegions f' g'
  simp only [stackedRegions, hpieces, amalgamate_map hΨ, Multiset.map_map]
  refine Multiset.map_congr rfl fun Q _ => ?_
  refine map_comap_of_pullback (h := Ψ) _ (fun x => by rcases x with x | x <;> rfl) ?_ Q
  rintro (c | c | c | ⟨z, i⟩) (x | x | x) h <;>
    simp [Ψ, outerAtom] at h
  · exact ⟨inl c, rfl, by subst h; rfl⟩
  · exact ⟨inr (inl c), rfl, by subst h; rfl⟩
  · exact ⟨inr (inr (z, i)), rfl, by subst h; rfl⟩

section assoc

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U) (h : DisorientedSurface U V)

/-- The seams of the two ways of stacking three surfaces correspond. -/
def stackedSeamAssoc : (f.stack g).StackedSeam h ≃ f.StackedSeam (g.stack h) where
  toFun := Quot.lift
    (Sum.elim (Quot.lift (Sum.elim (fun z => Quot.mk _ (inl z))
        fun z => Quot.mk _ (inr (Quot.mk _ (inl z))))
      (by rintro _ _ ⟨m, rfl, rfl⟩; exact Quot.sound ⟨m, rfl, rfl⟩))
      fun z => Quot.mk _ (inr (Quot.mk _ (inr z))))
    (by
      rintro _ _ ⟨m, rfl, rfl⟩
      exact congrArg (fun z => Quot.mk _ (inr z)) (Quot.sound ⟨m, rfl, rfl⟩))
  invFun := Quot.lift
    (Sum.elim (fun z => Quot.mk _ (inl (Quot.mk _ (inl z))))
      (Quot.lift (Sum.elim (fun z => Quot.mk _ (inl (Quot.mk _ (inr z))))
        fun z => Quot.mk _ (inr z))
        (by rintro _ _ ⟨m, rfl, rfl⟩; exact Quot.sound ⟨m, rfl, rfl⟩)))
    (by
      rintro _ _ ⟨m, rfl, rfl⟩
      exact congrArg (fun z => Quot.mk _ (inl z)) (Quot.sound ⟨m, rfl, rfl⟩))
  left_inv := by
    refine Quot.ind fun x => ?_
    rcases x with x | x
    · induction x using Quot.ind with | mk x => ?_
      rcases x with x | x <;> rfl
    · rfl
  right_inv := by
    refine Quot.ind fun x => ?_
    rcases x with x | x
    · rfl
    · induction x using Quot.ind with | mk x => ?_
      rcases x with x | x <;> rfl

/-- The atoms of three stacked surfaces. -/
private abbrev TripleAtom : Type :=
  S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ (V.Circle ⊕ f.StackedSeam (g.stack h) × Bool)))

/-- Gluing three surfaces in two stages is gluing all their pieces at once, on either side. -/
theorem isHomeomorphic_stack_assoc :
    ((f.stack g).stack h).IsHomeomorphic (f.stack (g.stack h)) := by
  refine ⟨stackedSeamAssoc f g h, by rintro (m | m) <;> rfl, ?_⟩
  set e := stackedSeamAssoc f g h
  -- the two pairwise stacks and the two outer diagrams inside the triple
  let L : f.StackAtom g → f.TripleAtom g h := Sum.map id (Sum.map id
    (Sum.map id fun x => inr (e (Quot.mk _ (inl x.1)), x.2)))
  let R : g.StackAtom h → f.TripleAtom g h := inr ∘ Sum.map id (Sum.map id
    (Sum.map id fun x => (Quot.mk _ (inr x.1), x.2)))
  let φ : SurfaceAtom U V h.Seam → f.TripleAtom g h := inr ∘ inr ∘ Sum.map id
    (Sum.map id fun x => (Quot.mk _ (inr (Quot.mk _ (inr x.1))), x.2))
  let ψ : SurfaceAtom S T f.Seam → f.TripleAtom g h := Sum.map id
    (Sum.map id fun x => inr (inr (Quot.mk _ (inl x.1), x.2)))
  let ιL : (f.stack g).StackAtom h → f.TripleAtom g h := Sum.map id
    (inr ∘ Sum.map id (Sum.map id (Prod.map e id)))
  let ιR : f.StackAtom (g.stack h) → f.TripleAtom g h := Sum.map id (Sum.map id inr)
  let out : SurfaceAtom S V (f.StackedSeam (g.stack h)) → f.TripleAtom g h :=
    Sum.map id (inr ∘ inr)
  have hL : ∀ c, (∀ b, ιL b ≠ c) → ∃ t, c = inr (inl t) := by
    rintro (s | t | u | v | ⟨z, i⟩) hc
    · exact absurd rfl (hc (inl s))
    · exact ⟨t, rfl⟩
    · exact absurd rfl (hc (inr (inl u)))
    · exact absurd rfl (hc (inr (inr (inl v))))
    · exact absurd (by simp [ιL]) (hc (inr (inr (inr (e.symm z, i)))))
  have hR : ∀ c, (∀ b, ιR b ≠ c) → ∃ u, c = inr (inr (inl u)) := by
    rintro (s | t | u | v | ⟨z, i⟩) hc
    · exact absurd rfl (hc (inl s))
    · exact absurd rfl (hc (inr (inl t)))
    · exact ⟨u, rfl⟩
    · exact absurd rfl (hc (inr (inr (inl v))))
    · exact absurd rfl (hc (inr (inr (inr (z, i)))))
  let X := (amalgamate (stackPieces f g)).map (ComponentData.map L) +
    h.regions.map (ComponentData.map φ)
  let Y := f.regions.map (ComponentData.map ψ) +
    (amalgamate (stackPieces g h)).map (ComponentData.map R)
  let All := f.regions.map (ComponentData.map ψ) +
    g.regions.map (ComponentData.map fun a => L (upperAtom f g a)) +
      h.regions.map (ComponentData.map φ)
  have hX : amalgamate X = amalgamate All := by
    show amalgamate (_ + _) = _
    rw [amalgamate_map_amalgamate_add]
    simp only [All, stackPieces, Multiset.map_add, Multiset.map_map, Function.comp_def,
      ComponentData.map_map]
    congr 3
    refine Multiset.map_congr rfl fun p _ => ?_
    congr 1
    funext x; rcases x with x | x | ⟨z, c⟩ <;> rfl
  have hY : amalgamate Y = amalgamate All := by
    show amalgamate (_ + _) = _
    rw [add_comm, amalgamate_map_amalgamate_add, add_comm]
    simp only [All, stackPieces, Multiset.map_add, Multiset.map_map, Function.comp_def,
      ComponentData.map_map, add_assoc]
    congr 2
    refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun p _ => ?_)
      (Multiset.map_congr rfl fun p _ => ?_) <;>
    · congr 1
      funext x; rcases x with x | x | ⟨z, c⟩ <;> rfl
  have hιL : Function.Injective ιL := Function.injective_id.sumMap (Sum.inr_injective.comp
    (Function.injective_id.sumMap
      (Function.injective_id.sumMap (e.injective.prodMap Function.injective_id))))
  have hιR : Function.Injective ιR :=
    Function.injective_id.sumMap (Function.injective_id.sumMap Sum.inr_injective)
  have hPX : stackPieces (f.stack g) h = X.map (comap ιL) := by
    show (stackedRegions f g).map _ + _ = _
    simp only [X, stackedRegions, Multiset.map_add, Multiset.map_map]
    refine congrArg₂ (· + ·) ((Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun Q _ => ?_))
      (Multiset.map_congr rfl fun p _ => ?_)
    · refine map_comap_of_pullback (h := L) _ ?_ ?_ Q
      · rintro (x | x | ⟨z, i⟩) <;> rfl
      · rintro (c | c | c | ⟨z, i⟩) (x | x | x | ⟨w, j⟩) hc <;>
          simp [L, ιL, e.injective.eq_iff] at hc
        · exact ⟨inl c, rfl, by subst hc; rfl⟩
        · exact ⟨inr (inl c), rfl, by subst hc; rfl⟩
        · exact ⟨inr (inr (z, i)), rfl, by obtain ⟨rfl, rfl⟩ := hc; rfl⟩
    · have hφ : φ = ιL ∘ upperAtom (f.stack g) h := by
        funext x; rcases x with x | x | ⟨z, i⟩ <;> rfl
      rw [Function.comp_apply, hφ, ← ComponentData.map_map, comap_map ιL hιL]
  have hPY : stackPieces f (g.stack h) = Y.map (comap ιR) := by
    show _ + (stackedRegions g h).map _ = _
    simp only [Y, stackedRegions, Multiset.map_add, Multiset.map_map]
    refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun p _ => ?_)
      ((Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun Q _ => ?_))
    · have hψ : ψ = ιR ∘ lowerAtom f (g.stack h) := by
        funext x; rcases x with x | x | ⟨z, i⟩ <;> rfl
      rw [Function.comp_apply, hψ, ← ComponentData.map_map, comap_map ιR hιR]
    · refine map_comap_of_pullback (h := R) _ ?_ ?_ Q
      · rintro (x | x | ⟨z, i⟩) <;> rfl
      · rintro (c | c | c | ⟨z, i⟩) (x | x | x | ⟨w, j⟩) hc <;> simp [R, ιR] at hc
        · exact ⟨inl c, rfl, by subst hc; rfl⟩
        · exact ⟨inr (inl c), rfl, by subst hc; rfl⟩
        · exact ⟨inr (inr (z, i)), rfl, by obtain ⟨rfl, rfl⟩ := hc; rfl⟩
  show (stackedRegions (f.stack g) h).map (ComponentData.map (renameSeams ⇑e)) =
    stackedRegions f (g.stack h)
  have hl : amalgamate (stackPieces (f.stack g) h) = (amalgamate All).map (comap ιL) := by
    refine ((congrArg amalgamate hPX).trans (amalgamate_map_comap_of_forgotten ιL ?_)).trans
        (congrArg _ hX)
    intro c hc
    obtain ⟨t, rfl⟩ := hL c fun b hb => hc ⟨b, hb⟩
    refine le_trans (le_of_eq ((@Multiset.countP_add _ _ (_) _ _).trans ?_))
      (isSeparated_amalgamate (stackPieces f g) (inr (inl t)))
    refine (congrArg₂ (· + ·) (countP_map_of_iff L (d := inr (inl t)) ?_ _)
      (countP_map_eq_zero φ ?_ _)).trans (add_zero _)
    · rintro (x | x | x | x) <;> simp [L]
    · rintro (x | x | x) <;> simp [φ]
  have hr : amalgamate (stackPieces f (g.stack h)) = (amalgamate All).map (comap ιR) := by
    refine ((congrArg amalgamate hPY).trans (amalgamate_map_comap_of_forgotten ιR ?_)).trans
        (congrArg _ hY)
    intro c hc
    obtain ⟨u, rfl⟩ := hR c fun b hb => hc ⟨b, hb⟩
    refine le_trans (le_of_eq ((@Multiset.countP_add _ _ (_) _ _).trans ?_))
      (isSeparated_amalgamate (stackPieces g h) (inr (inl u)))
    refine (congrArg₂ (· + ·) (countP_map_eq_zero ψ ?_ _)
      (countP_map_of_iff R (d := inr (inl u)) ?_ _)).trans (zero_add _)
    · rintro (x | x | x) <;> simp [ψ]
    · rintro (x | x | x | x) <;> simp [R]
  simp only [stackedRegions, hl, hr, Multiset.map_map]
  refine Multiset.map_congr rfl fun Q _ => ?_
  have hout : ιR ∘ outerAtom f (g.stack h) = out := by funext x; rcases x with x | x <;> rfl
  simp only [Function.comp_apply, comap_comap, hout]
  refine (map_comap_of_pullback (h := id) (f' := out) _ ?_ ?_ Q).trans
      (by rw [ComponentData.map_id])
  · rintro (x | x | ⟨z, i⟩) <;> rfl
  · rintro c (x | x | ⟨z, i⟩) rfl
    · exact ⟨inl x, rfl, rfl⟩
    · exact ⟨inr (inl x), rfl, rfl⟩
    · exact ⟨inr (inr (e.symm z, i)), by simp [out, outerAtom, ιL], by simp [renameSeams]⟩

end assoc

/-- A product surface below changes nothing, up to homeomorphism. -/
theorem isHomeomorphic_refl_stack (f : DisorientedSurface S T) :
    ((DisorientedSurface.refl S).stack f).IsHomeomorphic f := by
  let e : (DisorientedSurface.refl S).StackedSeam f ≃ f.Seam :=
    { toFun := Quot.lift (Sum.elim (fun m => f.seamOf (inl m)) id) fun _ _ ⟨_, ha, hb⟩ => by
        subst ha hb; rfl
      invFun := fun z => Quot.mk _ (inr z)
      left_inv := by
        refine Quot.ind fun x => ?_
        rcases x with m | z
        · exact (Quot.sound ⟨m, rfl, rfl⟩).symm
        · rfl
      right_inv := fun _ => rfl }
  refine ⟨e, by rintro (m | m) <;> rfl, ?_⟩
  let Ψ : (DisorientedSurface.refl S).StackAtom f → SurfaceAtom S T f.Seam :=
    Sum.elim inl (Sum.map id (Sum.map id (Prod.map e id)))
  set X := stackPieces (DisorientedSurface.refl S) f
  have hX : amalgamate (X.map (ComponentData.map Ψ)) = f.regions := by
    show amalgamate ((_ + _ : Multiset (ComponentData _)).map _) = _
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
    have hup : f.regions.map (ComponentData.map Ψ ∘
        ComponentData.map (upperAtom (DisorientedSurface.refl S) f)) = f.regions := by
      refine (Multiset.map_congr rfl fun p _ => ?_).trans (Multiset.map_id' _)
      rw [Function.comp_apply, ComponentData.map_map]
      refine (congrArg (fun k => ComponentData.map k p) ?_).trans (ComponentData.map_id p)
      funext x; rcases x with x | x | x <;> rfl
    rw [hup]
    have hF : amalgamate f.regions = f.regions :=
      IsSeparated.amalgamate_eq fun a => (f.countP_eq_one a).le
    refine (amalgamate_add_of_forall_subset ?_).trans hF
    rw [hF]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨rfl, rfl, Finset.Nonempty.image (Finset.Nonempty.image ?_ _) _, ?_⟩
    · rcases z with c | x <;> exact Finset.insert_nonempty _ _
    rcases z with c | ⟨m, b⟩
    · obtain ⟨r, hr, hc⟩ := Multiset.countP_pos.1
        (Nat.one_pos.trans_eq (f.countP_eq_one (inl c)).symm)
      refine ⟨r, hr, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hc
      · obtain rfl := Finset.mem_singleton.1 hw
        exact hc
    · obtain ⟨r, hr, hc⟩ := Multiset.countP_pos.1
        (Nat.one_pos.trans_eq (f.countP_eq_one (sideAtom f.seamOf (inl m, b))).symm)
      refine ⟨r, hr, ?_⟩
      have h := (f.isRegion r hr).1 (inl m, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hc
      · obtain rfl := Finset.mem_singleton.1 hw
        exact (Finset.mem_filter.1 h).2
  -- each middle circle shares its component with the circle below it
  have pair : ∀ Q ∈ amalgamate X, ∀ c, inr (inl c) ∈ Q.boundary ↔ inl c ∈ Q.boundary := by
    intro Q hQ c
    have hp : (⟨{inl c, inr (inl c)}, 0, 0⟩ :
        ComponentData ((DisorientedSurface.refl S).StackAtom f)) ∈ X := by
      refine Multiset.mem_add.2 (.inl (Multiset.mem_map.2
        ⟨⟨{inl c, inr (inl c)}, 0, 0⟩, ?_, ?_⟩))
      · exact Multiset.mem_map.2 ⟨_, Finset.mem_image.2 ⟨inl c, Finset.mem_univ _, rfl⟩, rfl⟩
      · ext1 <;> simp [lowerAtom]
    exact GluedTogether.of_mem hp (by simp) (by simp) Q hQ
  have key : ∀ Q ∈ amalgamate X,
      (Q.comap (outerAtom (DisorientedSurface.refl S) f)).map (renameSeams ⇑e) = Q.map Ψ := by
    intro Q hQ
    ext1
    · ext a
      simp only [map_boundary, Finset.mem_image, mem_comap_boundary]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, by rcases x with x | x | x <;> rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases x with c | c | x
        · exact ⟨inl c, hx, rfl⟩
        · exact ⟨inl c, (pair Q hQ c).1 hx, rfl⟩
        · exact ⟨inr x, hx, by rcases x with x | x <;> rfl⟩
    all_goals rfl
  show (stackedRegions (DisorientedSurface.refl S) f).map
    (ComponentData.map (renameSeams ⇑e)) = f.regions
  rw [stackedRegions, Multiset.map_map]
  refine ((Multiset.map_congr rfl key).trans ?_).trans hX
  refine (amalgamate_map_of_forall Ψ ?_).symm
  intro Q hQ Q' _ a ha b _ hab
  rcases a with c | c | a <;> rcases b with d | d | b <;> simp [Ψ] at hab
  · exact hab ▸ ha
  · exact hab ▸ (pair Q hQ c).2 ha
  · exact hab ▸ (pair Q hQ c).1 ha
  · exact hab ▸ ha
  · have : a = b := by
      rcases a with a | ⟨a, i⟩ <;> rcases b with b | ⟨b, j⟩ <;>
        simp [e.injective.eq_iff] at hab ⊢ <;> exact hab
    exact this ▸ ha

/-- A product surface above changes nothing, up to homeomorphism. -/
theorem isHomeomorphic_stack_refl (f : DisorientedSurface S T) :
    (f.stack (DisorientedSurface.refl T)).IsHomeomorphic f := by
  let e : f.StackedSeam (DisorientedSurface.refl T) ≃ f.Seam :=
    { toFun := Quot.lift (Sum.elim id fun m => f.seamOf (inr m)) fun _ _ ⟨_, ha, hb⟩ => by
        subst ha hb; rfl
      invFun := fun z => Quot.mk _ (inl z)
      left_inv := by
        refine Quot.ind fun x => ?_
        rcases x with z | m
        · rfl
        · exact Quot.sound ⟨m, rfl, rfl⟩
      right_inv := fun _ => rfl }
  refine ⟨e, by rintro (m | m) <;> rfl, ?_⟩
  let Ψ : f.StackAtom (DisorientedSurface.refl T) → SurfaceAtom S T f.Seam :=
    Sum.map id (Sum.elim inl (Sum.map id (Prod.map e id)))
  set X := stackPieces f (DisorientedSurface.refl T)
  have hX : amalgamate (X.map (ComponentData.map Ψ)) = f.regions := by
    show amalgamate ((_ + _ : Multiset (ComponentData _)).map _) = _
    rw [Multiset.map_add, add_comm, Multiset.map_map, Multiset.map_map]
    have hup : f.regions.map (ComponentData.map Ψ ∘
        ComponentData.map (lowerAtom f (DisorientedSurface.refl T))) = f.regions := by
      refine (Multiset.map_congr rfl fun p _ => ?_).trans (Multiset.map_id' _)
      rw [Function.comp_apply, ComponentData.map_map]
      refine (congrArg (fun k => ComponentData.map k p) ?_).trans (ComponentData.map_id p)
      funext x; rcases x with x | x | x <;> rfl
    rw [hup]
    have hF : amalgamate f.regions = f.regions :=
      IsSeparated.amalgamate_eq fun a => (f.countP_eq_one a).le
    refine (amalgamate_add_of_forall_subset ?_).trans hF
    rw [hF]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨rfl, rfl, Finset.Nonempty.image (Finset.Nonempty.image ?_ _) _, ?_⟩
    · rcases z with c | x <;> exact Finset.insert_nonempty _ _
    rcases z with c | ⟨m, b⟩
    · obtain ⟨r, hr, hc⟩ := Multiset.countP_pos.1
        (Nat.one_pos.trans_eq (f.countP_eq_one (inr (inl c))).symm)
      refine ⟨r, hr, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hc
      · obtain rfl := Finset.mem_singleton.1 hw
        exact hc
    · obtain ⟨r, hr, hc⟩ := Multiset.countP_pos.1
        (Nat.one_pos.trans_eq (f.countP_eq_one (sideAtom f.seamOf (inr m, b))).symm)
      refine ⟨r, hr, ?_⟩
      have h := (f.isRegion r hr).1 (inr m, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hc
      · obtain rfl := Finset.mem_singleton.1 hw
        exact (Finset.mem_filter.1 h).2
  -- each middle circle shares its component with the circle above it
  have pair : ∀ Q ∈ amalgamate X, ∀ c, inr (inl c) ∈ Q.boundary ↔ inr (inr (inl c)) ∈
      Q.boundary := by
    intro Q hQ c
    have hp : (⟨{inr (inl c), inr (inr (inl c))}, 0, 0⟩ :
        ComponentData (f.StackAtom (DisorientedSurface.refl T))) ∈ X := by
      refine Multiset.mem_add.2 (.inr (Multiset.mem_map.2
        ⟨⟨{inl c, inr (inl c)}, 0, 0⟩, ?_, ?_⟩))
      · exact Multiset.mem_map.2 ⟨_, Finset.mem_image.2 ⟨inl c, Finset.mem_univ _, rfl⟩, rfl⟩
      · ext1 <;> simp [upperAtom]
    exact GluedTogether.of_mem hp (by simp) (by simp) Q hQ
  have key : ∀ Q ∈ amalgamate X,
      (Q.comap (outerAtom f (DisorientedSurface.refl T))).map (renameSeams ⇑e) = Q.map Ψ := by
    intro Q hQ
    ext1
    · ext a
      simp only [map_boundary, Finset.mem_image, mem_comap_boundary]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, by rcases x with x | x | x <;> rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases x with c | c | x
        · exact ⟨inl c, hx, rfl⟩
        · exact ⟨inr (inl c), (pair Q hQ c).1 hx, rfl⟩
        · exact ⟨inr x, hx, by rcases x with x | x <;> rfl⟩
    all_goals rfl
  show (stackedRegions f (DisorientedSurface.refl T)).map
    (ComponentData.map (renameSeams ⇑e)) = f.regions
  rw [stackedRegions, Multiset.map_map]
  refine ((Multiset.map_congr rfl key).trans ?_).trans hX
  refine (amalgamate_map_of_forall Ψ ?_).symm
  intro Q hQ Q' _ a ha b _ hab
  rcases a with a | a | a | ⟨a, i⟩ <;> rcases b with b | b | b | ⟨b, j⟩ <;>
    simp [Ψ, e.injective.eq_iff] at hab
  · exact hab ▸ ha
  · exact hab ▸ ha
  · exact hab ▸ (pair Q hQ a).1 ha
  · exact hab ▸ (pair Q hQ a).2 ha
  · exact hab ▸ ha
  · obtain ⟨rfl, rfl⟩ := hab
    exact ha

/-- Euler characteristics add under stacking, the middle diagram having none. -/
theorem eulerChar_stack (f : DisorientedSurface S T) (g : DisorientedSurface T U) :
    (f.stack g).eulerChar = f.eulerChar + g.eulerChar := by
  obtain ⟨D, hD, hA, -⟩ := exists_grouping (stackPieces f g)
  have h : (((f.stack g).regions.map ComponentData.degree)).sum =
      ((stackPieces f g).map ComponentData.degree).sum := by
    show ((stackedRegions f g).map ComponentData.degree).sum = _
    rw [stackedRegions, hA, ← hD, Multiset.map_join, Multiset.sum_join, Multiset.map_map,
      Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun P _ => by
      simp [Cobordism.degree_sum])
  have := four_mul_eulerChar (f.stack g)
  rw [h, stackPieces, Multiset.map_add, Multiset.map_map, Multiset.map_map,
      Multiset.sum_add] at this
  simp only [Function.comp_def, ComponentData.map_degree, ← four_mul_eulerChar] at this
  omega

/-- A stack of surfaces without dots has none. -/
theorem IsUndotted.stack {f : DisorientedSurface S T} {g : DisorientedSurface T U}
    (hf : f.IsUndotted) (hg : g.IsUndotted) : (f.stack g).IsUndotted := by
  intro p hp
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨P, hP, rfl, -, -⟩ := exists_pieces_of_mem_amalgamate hQ
  rw [comap_dots, Cobordism.dots_sum]
  refine Multiset.sum_eq_zero fun d hd => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hd
  rcases Multiset.mem_add.1 (Multiset.mem_of_le hP hx) with hx | hx <;>
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  exacts [hf y hy, hg y hy]

/-- The product surface has no dots. -/
theorem isUndotted_refl (S : DisorientedSmoothing) : (DisorientedSurface.refl S).IsUndotted := by
  intro p hp
  obtain ⟨B, -, rfl⟩ := Multiset.mem_map.1 hp
  rfl

/-- Degrees add under stacking. -/
theorem degree_stack (f : DisorientedSurface S T) (g : DisorientedSurface T U) :
    (f.stack g).degree = f.degree + g.degree := by
  obtain ⟨D, hD, hA, -⟩ := exists_grouping (stackPieces f g)
  have h : ((f.stack g).regions.map ComponentData.dots).sum =
      ((stackPieces f g).map ComponentData.dots).sum := by
    show ((stackedRegions f g).map ComponentData.dots).sum = _
    rw [stackedRegions, hA, ← hD, Multiset.map_join, Multiset.sum_join, Multiset.map_map,
      Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun P _ => by simp [Cobordism.dots_sum])
  rw [degree, degree, degree, eulerChar_stack, h, stackPieces, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, ComponentData.map_dots]
  push_cast
  ring

/-- The product surface of a diagram has Euler characteristic zero. -/
theorem eulerChar_refl (S : DisorientedSmoothing) : (DisorientedSurface.refl S).eulerChar = 0 := by
  simp [eulerChar, DisorientedSurface.refl, productRegions]

end DisorientedSurface

end Canon.ClarkMorrisonWalker
