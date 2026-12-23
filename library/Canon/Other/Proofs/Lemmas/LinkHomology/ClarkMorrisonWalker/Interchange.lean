import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StackLaws
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Operations

/-!
# Stacking and putting side by side

Stacking commutes with putting side by side and with relabelling the upper end, and the three
operations respect homeomorphisms. So a picture put beside a product may be cut in two levels.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum ComponentData

variable {S T U S' T' U' : DisorientedSmoothing}

namespace DisorientedSurface

/-- Renaming twice is renaming once, piece by piece. -/
theorem map_map_congr {α β γ : Type*} {s : Multiset α} {g : α → β} {f : β → γ} {h : α → γ}
    (H : ∀ p, f (g p) = h p) : (s.map g).map f = s.map h :=
  (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun p _ => H p)

/-- Renamings of atoms that agree on atoms agree on pieces. -/
theorem map_map_eq {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    {p : ComponentData α} {f : α → β} {g : β → δ} {f' : α → γ} {g' : γ → δ}
    (H : ∀ x, g (f x) = g' (f' x)) : (p.map f).map g = (p.map f').map g' :=
  (ComponentData.map_map f g p).trans
    ((congrArg (fun k => p.map k) (funext H)).trans (ComponentData.map_map f' g' p).symm)

section interchange

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U)
  (f' : DisorientedSurface S' T') (g' : DisorientedSurface T' U')

/-- The seams of a stack of juxtapositions are those of the two stacks. -/
def interchangeSeam :
    (f.sideBySide f').StackedSeam (g.sideBySide g') ≃ f.StackedSeam g ⊕ f'.StackedSeam g' where
  toFun := Quot.lift
    (Sum.elim (Sum.map (fun z => Quot.mk _ (inl z)) fun z => Quot.mk _ (inl z))
      (Sum.map (fun z => Quot.mk _ (inr z)) fun z => Quot.mk _ (inr z)))
    (by
      rintro _ _ ⟨m | m, rfl, rfl⟩
      · exact congrArg inl (Quot.sound ⟨m, rfl, rfl⟩)
      · exact congrArg inr (Quot.sound ⟨m, rfl, rfl⟩))
  invFun := Sum.elim
    (Quot.lift (fun z => Quot.mk _ (Sum.map inl inl z))
      (by rintro _ _ ⟨m, rfl, rfl⟩; exact Quot.sound ⟨inl m, rfl, rfl⟩))
    (Quot.lift (fun z => Quot.mk _ (Sum.map inr inr z))
      (by rintro _ _ ⟨m, rfl, rfl⟩; exact Quot.sound ⟨inr m, rfl, rfl⟩))
  left_inv := by
    refine Quot.ind fun x => ?_
    rcases x with (x | x) | (x | x) <;> rfl
  right_inv := by
    rintro (x | x) <;> induction x using Quot.ind with | mk x => rcases x with x | x <;> rfl

/-- Stacking juxtapositions is juxtaposing stacks. -/
theorem isHomeomorphic_sideBySide_stack :
    ((f.sideBySide f').stack (g.sideBySide g')).IsHomeomorphic
      ((f.stack g).sideBySide (f'.stack g')) := by
  classical
  let e := interchangeSeam f g f' g'
  refine ⟨e, by rintro ((m | m) | (m | m)) <;> rfl, ?_⟩
  let LL : f.StackAtom g → (f.sideBySide f').StackAtom (g.sideBySide g') :=
    Sum.map inl (Sum.map inl (Sum.map inl (Prod.map (fun z => e.symm (inl z)) id)))
  let RR : f'.StackAtom g' → (f.sideBySide f').StackAtom (g.sideBySide g') :=
    Sum.map inr (Sum.map inr (Sum.map inr (Prod.map (fun z => e.symm (inr z)) id)))
  have hLL : Function.Injective LL := inl_injective.sumMap (inl_injective.sumMap
    (inl_injective.sumMap ((e.symm.injective.comp inl_injective).prodMap Function.injective_id)))
  have hRR : Function.Injective RR := inr_injective.sumMap (inr_injective.sumMap
    (inr_injective.sumMap ((e.symm.injective.comp inr_injective).prodMap Function.injective_id)))
  have hne : ∀ a b, LL a ≠ RR b := by
    rintro (a | a | a | ⟨a, i⟩) (b | b | b | ⟨b, j⟩) <;> simp [LL, RR]
  have hpieces : stackPieces (f.sideBySide f') (g.sideBySide g') =
      (stackPieces f g).map (ComponentData.map LL) +
        (stackPieces f' g').map (ComponentData.map RR) := by
    show (f.regions.map _ + f'.regions.map _).map _ + (g.regions.map _ + g'.regions.map _).map _ =
      (_ + _ : Multiset (ComponentData _)).map _ + (_ + _ : Multiset (ComponentData _)).map _
    refine (congrArg₂ (· + ·) (Multiset.map_add _ _ _) (Multiset.map_add _ _ _)).trans
      ((add_add_add_comm _ _ _ _).trans (Eq.trans ?_
        (congrArg₂ (· + ·) (Multiset.map_add _ _ _) (Multiset.map_add _ _ _)).symm))
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_) <;>
      refine (map_map_congr fun p => ?_).trans (map_map_congr fun p => rfl).symm <;>
      refine map_map_eq ?_ <;> rintro (x | x | ⟨x, i⟩) <;> rfl
  have hL : ∀ Q : ComponentData (f.StackAtom g),
      ((Q.map LL).comap (outerAtom (f.sideBySide f') (g.sideBySide g'))).map (renameSeams e) =
        (Q.comap (outerAtom f g)).map leftAtom := by
    intro Q
    ext1
    · ext a
      simp only [map_boundary, Finset.mem_image, mem_comap_boundary]
      constructor
      · rintro ⟨x, ⟨y, hy, hxy⟩, rfl⟩
        rcases x with (x | x) | (x | x) | ⟨z, i⟩ <;> rcases y with y | y | y | ⟨y, j⟩ <;>
          simp [outerAtom, LL] at hxy
        · exact ⟨inl y, hy, by subst hxy; rfl⟩
        · exact ⟨inr (inl y), hy, by subst hxy; rfl⟩
        · exact ⟨inr (inr (y, j)), hy, by
            obtain ⟨rfl, rfl⟩ := hxy; simp [renameSeams, leftAtom]⟩
      · rintro ⟨x, hx, rfl⟩
        rcases x with x | x | ⟨z, i⟩
        · exact ⟨inl (inl x), ⟨_, hx, rfl⟩, rfl⟩
        · exact ⟨inr (inl (inl x)), ⟨_, hx, rfl⟩, rfl⟩
        · exact ⟨inr (inr (e.symm (inl z), i)), ⟨_, hx, rfl⟩, by simp [renameSeams, leftAtom]⟩
    all_goals rfl
  have hR : ∀ Q : ComponentData (f'.StackAtom g'),
      ((Q.map RR).comap (outerAtom (f.sideBySide f') (g.sideBySide g'))).map (renameSeams e) =
        (Q.comap (outerAtom f' g')).map rightAtom := by
    intro Q
    ext1
    · ext a
      simp only [map_boundary, Finset.mem_image, mem_comap_boundary]
      constructor
      · rintro ⟨x, ⟨y, hy, hxy⟩, rfl⟩
        rcases x with (x | x) | (x | x) | ⟨z, i⟩ <;> rcases y with y | y | y | ⟨y, j⟩ <;>
          simp [outerAtom, RR] at hxy
        · exact ⟨inl y, hy, by subst hxy; rfl⟩
        · exact ⟨inr (inl y), hy, by subst hxy; rfl⟩
        · exact ⟨inr (inr (y, j)), hy, by
            obtain ⟨rfl, rfl⟩ := hxy; simp [renameSeams, rightAtom]⟩
      · rintro ⟨x, hx, rfl⟩
        rcases x with x | x | ⟨z, i⟩
        · exact ⟨inl (inr x), ⟨_, hx, rfl⟩, rfl⟩
        · exact ⟨inr (inl (inr x)), ⟨_, hx, rfl⟩, rfl⟩
        · exact ⟨inr (inr (e.symm (inr z), i)), ⟨_, hx, rfl⟩, by simp [renameSeams, rightAtom]⟩
    all_goals rfl
  show (stackedRegions _ _).map _ =
    (stackedRegions f g).map _ + (stackedRegions f' g').map _
  simp only [stackedRegions, hpieces]
  rw [amalgamate_add_of_not_meets, amalgamate_map hLL, amalgamate_map hRR]
  · refine (congrArg (Multiset.map _) (Multiset.map_add _ _ _)).trans
      ((Multiset.map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_))
    · refine (congrArg (Multiset.map _) (map_map_congr fun Q => rfl)).trans
        ((map_map_congr fun Q => hL Q).trans (map_map_congr fun Q => rfl).symm)
    · refine (congrArg (Multiset.map _) (map_map_congr fun Q => rfl)).trans
        ((map_map_congr fun Q => hR Q).trans (map_map_congr fun Q => rfl).symm)
  · intro p hp q hq hm
    obtain ⟨p', -, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨q', -, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨a, ha, hb⟩ := meets_iff.1 hm
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hb
    exact hne x y hy.symm

end interchange

/-- Juxtaposition respects homeomorphism. -/
theorem IsHomeomorphic.sideBySide {f f₁ : DisorientedSurface S T}
    {g g₁ : DisorientedSurface S' T'} (hf : f.IsHomeomorphic f₁) (hg : g.IsHomeomorphic g₁) :
    (f.sideBySide g).IsHomeomorphic (f₁.sideBySide g₁) := by
  obtain ⟨a, ha, hfr⟩ := hf
  obtain ⟨b, hb, hgr⟩ := hg
  refine ⟨a.sumCongr b, ?_, ?_⟩
  · rintro ((m | m) | (m | m)) <;>
      first | exact congrArg inl (ha _) | exact congrArg inr (hb _)
  show (f.regions.map _ + g.regions.map _).map _ = f₁.regions.map _ + g₁.regions.map _
  rw [← hfr, ← hgr]
  refine (Multiset.map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_) <;>
  · refine (map_map_congr fun p => ?_).trans (map_map_congr fun p => rfl).symm
    exact map_map_eq fun x => by rcases x with x | x | ⟨x, i⟩ <;> rfl

/-- Relabelling respects homeomorphism. -/
theorem IsHomeomorphic.relabel {f f₁ : DisorientedSurface S T} (hf : f.IsHomeomorphic f₁)
    (α : Relabelling S S') (β : Relabelling T T') :
    (f.relabel α β).IsHomeomorphic (f₁.relabel α β) := by
  obtain ⟨a, ha, hfr⟩ := hf
  refine ⟨a, fun m => ha _, ?_⟩
  show (f.regions.map _).map _ = f₁.regions.map _
  rw [← hfr]
  refine (map_map_congr fun p => ?_).trans (map_map_congr fun p => rfl).symm
  exact map_map_eq fun x => by rcases x with x | x | ⟨x, i⟩ <;> rfl

/-- Relabelling the upper end may be done after stacking. -/
theorem isHomeomorphic_stack_relabel (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    (β : Relabelling U U') :
    (f.stack (g.relabel (Relabelling.refl T) β)).IsHomeomorphic
      ((f.stack g).relabel (Relabelling.refl S) β) := by
  classical
  refine ⟨Equiv.refl _, by rintro (m | m) <;> rfl, ?_⟩
  let Ψ : f.StackAtom g → f.StackAtom (g.relabel (Relabelling.refl T) β) :=
    Sum.map id (Sum.map id (Sum.map β.circle id))
  have hΨ : Function.Injective Ψ := Function.injective_id.sumMap (Function.injective_id.sumMap
    (β.circle.injective.sumMap Function.injective_id))
  have hp : stackPieces f (g.relabel (Relabelling.refl T) β) =
      (stackPieces f g).map (ComponentData.map Ψ) := by
    show f.regions.map _ + (g.regions.map _).map _ = (_ + _ : Multiset (ComponentData _)).map _
    refine Eq.trans ?_ (Multiset.map_add _ _ _).symm
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Eq.trans (Multiset.map_congr rfl fun p _ => ?_) (map_map_congr fun p => rfl).symm
      exact (congrArg (fun k => ComponentData.map k p)
        (funext fun x => by rcases x with x | x | ⟨x, i⟩ <;> rfl)).trans
            (ComponentData.map_map _ _ p).symm
    · refine (map_map_congr fun p => ?_).trans (map_map_congr fun p => rfl).symm
      exact map_map_eq fun x => by rcases x with x | x | ⟨x, i⟩ <;> rfl
  show (stackedRegions _ _).map _ = (stackedRegions f g).map _
  simp only [stackedRegions, hp, amalgamate_map hΨ]
  refine (congrArg (Multiset.map _) (map_map_congr fun Q => rfl)).trans
    ((map_map_congr fun Q => ?_).trans (map_map_congr fun Q => rfl).symm)
  refine ((congrArg (fun k => ComponentData.map k _)
    (show renameSeams (Equiv.refl _) = id from funext fun x => by
      rcases x with x | x | x <;> rfl)).trans (ComponentData.map_id _)).trans
    (map_comap_of_pullback (h := Ψ) _ (fun x => by rcases x with x | x | x <;> rfl) ?_ Q).symm
  rintro (c | c | c | ⟨z, i⟩) (x | x | ⟨w, j⟩) h <;>
    simp [Ψ, outerAtom, Sum.map_inl, Sum.map_inr] at h
  · exact ⟨inl c, rfl, by subst h; rfl⟩
  · exact ⟨inr (inl c), rfl, congrArg inr h⟩
  · exact nomatch h
  · exact nomatch h
  · exact ⟨inr (inr (z, i)), rfl, congrArg inr h⟩

end DisorientedSurface

end Canon.ClarkMorrisonWalker
