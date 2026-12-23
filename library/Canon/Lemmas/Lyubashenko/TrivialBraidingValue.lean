import Canon.Lemmas.Lyubashenko.CTangleCap
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.Lemmas.TensorCat.VecG.DualCoend
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lyubashenko.LinkNumber

/-!
# Link numbers in graded vector spaces with trivial braiding

For a finite abelian group `G`, graded vector spaces with trivial associator, braiding and twist
have the coend with the basis `e_g`, `g ∈ G`.  Every coloured tangle without closed components
has, at one-dimensional colours, the matrix `(1)`, so the morphism induced on `F^{⊗m}` by a
tangle of a framed link is `1` on every basis vector and the number of the link at
`α = ∑ a_g e_g` is `(∑ a_g)^m`.

## Main results

* `Lyubashenko.TrivialBraiding.mat_eq_one_of_hasValue`: the values at one-dimensional colours.
* `Lyubashenko.TrivialBraiding.linkNumber_eq`: the numbers of the framed links.
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG TangleB
  TangleB.RibbonCat Autonomous.WordCat Autonomous

namespace Lyubashenko.TrivialBraiding

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G]

/-- Graded vector spaces with trivial associator and braiding. -/
abbrev TrivialVec (k : Type u) [CommRing k] (G : Type) [CommGroup G] :=
  VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))


/-- The middle of a composite at one-dimensional colours without closed components is
one-dimensional. -/
theorem card_eq_one_of_admits {u v w : List Bool} {f : FramedHom u v} {g : FramedHom v w}
    (hc : (FramedHom.stacking.comp f g).NoCircles) {vb vm vt : List (TrivialVec k G × Bool)}
    (hf : f.Admits (vb.map Prod.fst) (vm.map Prod.fst))
    (hg : g.Admits (vm.map Prod.fst) (vt.map Prod.fst))
    (hb : ∀ x ∈ vb, Fintype.card x.1.ι = 1) (ht : ∀ x ∈ vt, Fintype.card x.1.ι = 1) :
    ∀ x ∈ vm, Fintype.card x.1.ι = 1 := by
  classical
  let r : TrivialVec k G → TrivialVec k G := fun X => if Fintype.card X.ι = 1 then X else 𝟙_
      (TrivialVec k G)
  have hr : ∀ X, Fintype.card (r X).ι = 1 := fun X => by
    by_cases h : Fintype.card X.ι = 1
    · simp only [r, if_pos h, h]
    · simp only [r, if_neg h]; rfl
  have fix : ∀ l : List (TrivialVec k G × Bool), (∀ x ∈ l, Fintype.card x.1.ι = 1) →
      (l.map Prod.fst).map r = l.map Prod.fst := fun l hl =>
    (List.map_map ..).trans (List.map_congr_left fun x hx => if_pos (hl x hx))
  have e : (vm.map Prod.fst).map r = vm.map Prod.fst :=
    FramedHom.stacking.admits_comp_mid_unique hc (fix vb hb ▸ hf.map r) (fix vt ht ▸ hg.map r) hf hg
  intro x hx
  have hx' : x.1 ∈ (vm.map Prod.fst).map r := by rw [e]; exact List.mem_map_of_mem hx
  obtain ⟨y, -, hy⟩ := List.mem_map.1 hx'
  exact hy ▸ hr y

theorem card_listObj : ∀ l : List (TrivialVec k G × Bool), (∀ x ∈ l, Fintype.card x.1.ι = 1) →
    Fintype.card (listObj signedObj l).ι = 1
  | [], _ => rfl
  | (X, s) :: l, h => by
    have hX : Fintype.card (signedObj (X, s)).ι = 1 := by
      cases s <;> exact h (X, _) (List.mem_cons_self ..)
    refine (Fintype.card_prod _ _).trans ?_
    rw [hX, one_mul]
    exact card_listObj l fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem ones_id {X : TrivialVec k G} (h : Fintype.card X.ι = 1) (a b : X.ι) : mat (𝟙 X) a b = 1
    := by
  have := Fintype.card_le_one_iff_subsingleton.1 h.le
  rw [Subsingleton.elim b a, mat_id_apply_self]

theorem ones_mono {X Y : TrivialVec k G} (e : X.ι ≃ Y.ι) {he : Obj.DegPreserving X Y e}
    {s : X.ι → k}
    (hs : ∀ a, s a = 1) (h : Fintype.card X.ι = 1) (a : X.ι) (b : Y.ι) :
    mat (mono e he s) a b = 1 := by
  have := Fintype.card_le_one_iff_subsingleton.1 h.le
  have := e.symm.subsingleton
  rw [mat_mono_apply, if_pos (Subsingleton.elim _ _), hs]

theorem ones_comp {X Y Z : TrivialVec k G} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : ∀ a b, mat f a b = 1)
    (hg : ∀ a b, mat g a b = 1) (h : Fintype.card Y.ι = 1) (a : X.ι) (c : Z.ι) :
    mat (f ≫ g) a c = 1 := by
  rw [mat_comp_apply]
  simp [hf, hg, h]

theorem ones_tensor {X Y X' Y' : TrivialVec k G} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hf : ∀ a b, mat f a b = 1)
    (hg : ∀ a b, mat g a b = 1) (p : X.ι × X'.ι) (q : Y.ι × Y'.ι) :
    mat (f ⊗ₘ g) p q = 1 := by
  rw [mat_tensorHom, hf, hg, one_mul]

theorem ones_whiskerLeft {Z X Y : TrivialVec k G} {f : X ⟶ Y} (hZ : Fintype.card Z.ι = 1)
    (hf : ∀ a b, mat f a b = 1) (p : Z.ι × X.ι) (q : Z.ι × Y.ι) : mat (Z ◁ f) p q = 1 := by
  rw [← id_tensorHom]
  exact ones_tensor (ones_id hZ) hf p q

theorem ones_whiskerRight {Z X Y : TrivialVec k G} {f : X ⟶ Y} (hZ : Fintype.card Z.ι = 1)
    (hf : ∀ a b, mat f a b = 1) (p : X.ι × Z.ι) (q : Y.ι × Z.ι) : mat (f ▷ Z) p q = 1 := by
  rw [← tensorHom_id]
  exact ones_tensor hf (ones_id hZ) p q

theorem card_tensor {X Y : TrivialVec k G} (hX : Fintype.card X.ι = 1) (hY : Fintype.card Y.ι = 1) :
    Fintype.card (X ⊗ Y).ι = 1 :=
  (Fintype.card_prod X.ι Y.ι).trans (by rw [hX, hY])

theorem card_unit : Fintype.card (𝟙_ (TrivialVec k G)).ι = 1 := rfl

theorem cocycle_one (a b c : G) :
    (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)).1 a b c = 1 := rfl

theorem ones_associator {X Y Z : TrivialVec k G} (hX : Fintype.card X.ι = 1)
    (hY : Fintype.card Y.ι = 1)
    (hZ : Fintype.card Z.ι = 1) :
    (∀ a b, mat (α_ X Y Z).hom a b = 1) ∧ ∀ a b, mat (α_ X Y Z).inv a b = 1 := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · refine (congrArg (fun t => mat t a b) (VecG.associator_hom_eq ..)).trans ?_
    exact ones_mono _ (fun _ => by simp [cocycle_one]) (card_tensor (card_tensor hX hY) hZ) a b
  · refine (congrArg (fun t => mat t a b) (VecG.associator_inv_eq ..)).trans ?_
    exact ones_mono _ (fun _ => by simp [cocycle_one]) (card_tensor hX (card_tensor hY hZ)) a b

theorem ones_unitors {X : TrivialVec k G} (hX : Fintype.card X.ι = 1) :
    ((∀ a b, mat (λ_ X).hom a b = 1) ∧ ∀ a b, mat (λ_ X).inv a b = 1) ∧
      (∀ a b, mat (ρ_ X).hom a b = 1) ∧ ∀ a b, mat (ρ_ X).inv a b = 1 := by
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, fun a b => ?_, fun a b => ?_⟩
  · refine (congrArg (fun t => mat t a b) (VecG.leftUnitor_hom_eq ..)).trans ?_
    exact ones_mono _ (fun _ => by simp [cocycle_one]) (card_tensor card_unit hX) a b
  · refine (congrArg (fun t => mat t a b) (VecG.leftUnitor_inv_eq ..)).trans ?_
    exact ones_mono _ (fun _ => by simp [cocycle_one]) hX a b
  · refine (congrArg (fun t => mat t a b) (VecG.rightUnitor_hom_eq ..)).trans ?_
    exact ones_mono _ (fun _ => by simp [cocycle_one]) (card_tensor hX card_unit) a b
  · refine (congrArg (fun t => mat t a b) (VecG.rightUnitor_inv_eq ..)).trans ?_
    exact ones_mono _ (fun _ => by simp [cocycle_one]) hX a b

theorem ones_braiding {X Y : TrivialVec k G} (hX : Fintype.card X.ι = 1)
    (hY : Fintype.card Y.ι = 1) :
    (∀ a b, mat (β_ X Y).hom a b = 1) ∧ ∀ a b, mat (β_ X Y).inv a b = 1 := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [braiding_hom_eq]
    exact ones_mono _ (fun _ => by simp) (card_tensor hX hY) a b
  · rw [braiding_inv_eq]
    exact ones_mono _ (fun _ => by simp) (card_tensor hY hX) a b

theorem ones_evaluations {X : TrivialVec k G} (hX : Fintype.card X.ι = 1) :
    (∀ a b, mat (η_ X (Xᘁ : TrivialVec k G)) a b = 1) ∧
        (∀ a b, mat (ε_ X (Xᘁ : TrivialVec k G)) a b = 1) ∧
      (∀ a b, mat (η_ (ᘁX : TrivialVec k G) X) a b = 1) ∧ ∀ a b, mat (ε_ (ᘁX : TrivialVec k G) X)
          a b = 1 := by
  have := Fintype.card_le_one_iff_subsingleton.1 hX.le
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · exact (mat_coev X a b).trans (if_pos (Subsingleton.elim _ _))
  · refine (mat_ev X a b).trans ((if_pos (Subsingleton.elim _ _)).trans ?_)
    simp [evScalar, cocycle_one]
  · exact (mat_coevL X a b).trans (if_pos (Subsingleton.elim _ _))
  · refine (mat_evL X a b).trans ((if_pos (Subsingleton.elim _ _)).trans ?_)
    simp [evLScalar, cocycle_one]

theorem ones_appIso : ∀ X Y : List (TrivialVec k G × Bool), (∀ x ∈ X, Fintype.card x.1.ι = 1) →
    (∀ x ∈ Y, Fintype.card x.1.ι = 1) →
      (∀ a b, mat (appIso signedObj X Y).hom a b = 1) ∧
        ∀ a b, mat (appIso signedObj X Y).inv a b = 1
  | [], Y, _, hY => ⟨(ones_unitors (card_listObj Y hY)).1.2, (ones_unitors (card_listObj Y hY)).1.1⟩
  | (x, s) :: X, Y, hX, hY => by
    have hX' : ∀ z ∈ X, Fintype.card z.1.ι = 1 := fun z hz => hX z (List.mem_cons_of_mem _ hz)
    have hx : Fintype.card (signedObj (x, s)).ι = 1 := by
      cases s <;> exact hX (x, _) (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := ones_appIso X Y hX' hY
    have ha := ones_associator hx (card_listObj X hX') (card_listObj Y hY)
    have hm := card_tensor hx (card_tensor (card_listObj X hX') (card_listObj Y hY))
    exact ⟨ones_comp (ones_whiskerLeft hx h1) ha.2 hm, ones_comp ha.1 (ones_whiskerLeft hx h2) hm⟩

/-- At one-dimensional colours the value of a tangle without closed components is `(1)`. -/
theorem mat_eq_one_of_hasValue {v w : List Bool} {f : FramedHom v w}
    {vb vt : List (TrivialVec k G × Bool)}
    {φ : listObj signedObj vb ⟶ listObj signedObj vt}
    (h : FramedHom.HasValue (VecG.twist (1 : mulAbelianCocycles₃ G kˣ)) f vb vt φ)
    (hc : f.NoCircles) (hb : ∀ x ∈ vb, Fintype.card x.1.ι = 1)
    (ht : ∀ x ∈ vt, Fintype.card x.1.ι = 1) (a : (listObj signedObj vb).ι)
    (b : (listObj signedObj vt).ι) : mat φ a b = 1 := by
  have : Nonempty (TrivialVec k G) := ⟨𝟙_ (TrivialVec k G)⟩
  refine (h (fun {v w} f vb vt φ => f.Admits (vb.map Prod.fst) (vt.map Prod.fst) ∧
    (f.NoCircles → (∀ x ∈ vb, Fintype.card x.1.ι = 1) → (∀ x ∈ vt, Fintype.card x.1.ι = 1) →
      ∀ a b, mat φ a b = 1)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩).2 hc hb ht a b
  · exact fun l => ⟨FramedHom.admits_strands_map l, fun _ h _ => ones_id (card_listObj l h)⟩
  · refine fun s t X Y => ⟨(FramedHom.isClassOf_mk _ _).admits_iff.trans
      (TangleB.admits_crossing_iff true (!s) (!t)) |>.2 ⟨X, Y, rfl, rfl⟩, fun _ h _ => ?_⟩
    have hx : Fintype.card (signedObj (X, s)).ι = 1 := by cases s <;> exact h (X, _) (by simp)
    have hy : Fintype.card (signedObj (Y, t)).ι = 1 := by cases t <;> exact h (Y, _) (by simp)
    exact ones_comp (ones_whiskerLeft hx (ones_unitors hy).2.1)
      (ones_comp (ones_braiding hx hy).1 (ones_whiskerLeft hy (ones_unitors hx).2.2)
        (card_tensor hy hx)) (card_tensor hx hy)
  · refine fun s t X Y => ⟨(FramedHom.isClassOf_mk _ _).admits_iff.trans
      (TangleB.admits_crossing_iff false (!s) (!t)) |>.2 ⟨X, Y, rfl, rfl⟩, fun _ h _ => ?_⟩
    have hx : Fintype.card (signedObj (X, s)).ι = 1 := by cases s <;> exact h (X, _) (by simp)
    have hy : Fintype.card (signedObj (Y, t)).ι = 1 := by cases t <;> exact h (Y, _) (by simp)
    exact ones_comp (ones_whiskerLeft hx (ones_unitors hy).2.1)
      (ones_comp (ones_braiding hy hx).2 (ones_whiskerLeft hy (ones_unitors hx).2.2)
        (card_tensor hy hx)) (card_tensor hx hy)
  · refine fun X => ⟨(FramedHom.isClassOf_mk _ _).admits_iff.2
      ((TangleB.admits_cup_iff true).2 ⟨X, rfl, rfl⟩), fun _ _ h => ?_⟩
    have hx : Fintype.card X.ι = 1 := h (X, true) (by simp)
    exact ones_comp (ones_evaluations hx).1
        (ones_whiskerLeft hx (ones_unitors (X := (Xᘁ : TrivialVec k G)) hx).2.2)
      (card_tensor hx hx)
  · refine fun X => ⟨(FramedHom.isClassOf_mk _ _).admits_iff.2
      ((TangleB.admits_cup_iff false).2 ⟨X, rfl, rfl⟩), fun _ _ h => ?_⟩
    have hx : Fintype.card X.ι = 1 := h (X, true) (by simp)
    have hd : Fintype.card (Xᘁ : TrivialVec k G).ι = 1 := hx
    have ht : ∀ a b, mat ((VecG.twist (1 : mulAbelianCocycles₃ G kˣ)).inv.app X) a b = 1 :=
      fun a b => ones_mono (Equiv.refl X.ι).symm (he := (Obj.DegPreserving.refl X).symm)
        (fun _ => by simp) hx a b
    exact ones_comp (ones_comp (ones_comp (ones_evaluations hx).1 (ones_braiding hd hx).2
      (card_tensor hx hd)) (ones_whiskerLeft hd ht) (card_tensor hd hx))
      (ones_whiskerLeft hd (ones_unitors hx).2.2) (card_tensor hd hx)
  · refine fun X => ⟨(FramedHom.isClassOf_mk _ _).admits_iff.2
      ((TangleB.admits_cap_iff true).2 ⟨X, rfl, rfl⟩), fun _ h _ => ?_⟩
    have hx : Fintype.card X.ι = 1 := h (X, true) (by simp)
    exact ones_comp (ones_whiskerLeft (Z := (Xᘁ : TrivialVec k G)) hx (ones_unitors hx).2.1)
      (ones_evaluations hx).2.1 (card_tensor (X := (Xᘁ : TrivialVec k G)) hx hx)
  · refine fun X => ⟨(FramedHom.isClassOf_mk _ _).admits_iff.2
      ((TangleB.admits_cap_iff false).2 ⟨X, rfl, rfl⟩), fun _ h _ => ?_⟩
    have hx : Fintype.card X.ι = 1 := h (X, true) (by simp)
    have hd : Fintype.card (Xᘁ : TrivialVec k G).ι = 1 := hx
    have ht : ∀ a b, mat ((VecG.twist (1 : mulAbelianCocycles₃ G kˣ)).hom.app X) a b = 1 :=
      fun a b => ones_mono (Equiv.refl X.ι) (he := Obj.DegPreserving.refl X)
        (fun _ => by simp) hx a b
    exact ones_comp (ones_whiskerLeft hx (ones_unitors hd).2.1)
      (ones_comp (ones_whiskerRight hd ht) (ones_comp (ones_braiding hx hd).1
        (ones_evaluations hx).2.1 (card_tensor hd hx)) (card_tensor hx hd)) (card_tensor hx hd)
  · intro u v w f g h vb vm vt a b hh ha hb
    obtain rfl := (FramedHom.stacking.isComp_iff f g h).1 hh
    refine ⟨(FramedHom.stacking.admits_comp_iff f g).2 ⟨_, ha.1, hb.1⟩, fun hc h1 h2 => ?_⟩
    obtain ⟨c1, c2⟩ := FramedHom.stacking.noCircles_comp hc
    have hm := card_eq_one_of_admits hc ha.1 hb.1 h1 h2
    exact ones_comp (ha.2 c1 h1 hm) (hb.2 c2 hm h2) (card_listObj vm hm)
  · intro u v w z f g h vb vt vb' vt' a b hh ha hb
    obtain rfl := (FramedHom.stacking.isTensor_iff f g h).1 hh
    refine ⟨?_, fun hc h1 h2 => ?_⟩
    · rw [List.map_append, List.map_append]
      exact (FramedHom.stacking.admits_tensor_iff f g).2 ⟨_, _, _, _, rfl, rfl, ha.1, hb.1⟩
    obtain ⟨c1, c2⟩ := FramedHom.stacking.noCircles_tensor hc
    rw [List.forall_mem_append] at h1 h2
    exact ones_comp (ones_appIso vb vb' h1.1 h1.2).1
      (ones_comp (ones_tensor (ha.2 c1 h1.1 h2.1) (hb.2 c2 h1.2 h2.2))
        (ones_appIso vt vt' h2.1 h2.2).2
        (card_tensor (card_listObj vt h2.1) (card_listObj vt' h2.2)))
      (card_tensor (card_listObj vb h1.1) (card_listObj vb' h1.2))

theorem card_cutColours : ∀ (m : ℕ) (X : Fin m → TrivialVec k G), (∀ j, Fintype.card (X j).ι = 1) →
    ∀ x ∈ cutColours m X, Fintype.card x.1.ι = 1
  | 0, _, _ => by simp [cutColours]
  | m + 1, X, h => by
    simp only [cutColours, List.forall_mem_cons]
    exact ⟨h 0, h 0, card_cutColours m _ fun j => h j.succ⟩

theorem ones_cutObjIso : ∀ (m : ℕ) (X : Fin m → TrivialVec k G), (∀ j, Fintype.card (X j).ι = 1) →
    ∀ a b, mat (cutObjIso m X).hom a b = 1
  | 0, _, _ => ones_id card_unit
  | m + 1, X, h => by
    let Y : TrivialVec k G := X 0
    have hY : Fintype.card Y.ι = 1 := h 0
    have hd : Fintype.card (ᘁY : TrivialVec k G).ι = 1 := hY
    have hdd : Fintype.card ((ᘁY : TrivialVec k G)ᘁ : TrivialVec k G).ι = 1 := hY
    have hl := card_listObj _ (card_cutColours m _ fun j => h j.succ)
    have hr : ∀ a b, mat (rightDualIso (X := (ᘁY : TrivialVec k G)) (Y₁ := Y) inferInstance
        (RightRigidCategory.rightDual (ᘁY : TrivialVec k G)).exact).hom a b = 1 := by
      exact ones_comp (ones_unitors hY).2.2 (ones_comp
        (ones_whiskerLeft hY (ones_evaluations (X := (ᘁY : TrivialVec k G)) hd).1) (ones_comp
          (ones_whiskerLeft hY (ones_whiskerRight hdd (ones_id hd))) (ones_comp
            (ones_associator hY hd hdd).2 (ones_comp
              (ones_whiskerRight hdd (ones_evaluations hY).2.2.2) (ones_unitors hdd).1.1
              (card_tensor card_unit hdd)) (card_tensor (card_tensor hY hd) hdd))
          (card_tensor hY (card_tensor hd hdd))) (card_tensor hY (card_tensor hd hdd)))
        (card_tensor hY card_unit)
    exact ones_comp (ones_tensor (ones_whiskerRight hd hr)
      (ones_cutObjIso m _ fun j => h j.succ)) (ones_associator hdd hd hl).1
      (card_tensor (card_tensor hdd hd) hl)

variable [Fintype G] [DecidableEq G]

/-- Every basis vector of `F^{⊗m}` is hit by the legs at one-dimensional colours. -/
theorem exists_mat_powLegs : ∀ (m : ℕ)
    (q : (BraidRep.tensorPow (coendObj k (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ G kˣ))) m).ι),
    ∃ X : Fin m → TrivialVec k G, (∀ j, Fintype.card (X j).ι = 1) ∧ ∃ p, ∀ q',
      mat (powLegs (𝟭 (TrivialVec k G)) coendι m X) p q' = if q = q' then 1 else 0
  | 0, ⟨⟩ => ⟨Fin.elim0, fun j => j.elim0, PUnit.unit, fun ⟨⟩ =>
      (mat_id_apply_self (𝟙_ (TrivialVec k G)) PUnit.unit).trans (if_pos rfl).symm⟩
  | m + 1, (g, q) => by
    obtain ⟨X, hX, p, hp⟩ := exists_mat_powLegs m q
    refine ⟨Fin.cons (single k _ g) X, Fin.cases rfl hX, ((PUnit.unit, PUnit.unit), p), ?_⟩
    rintro ⟨g', q'⟩
    have e : powLegs (𝟭 (TrivialVec k G)) coendι (m + 1) (Fin.cons (single k _ g) X) =
        coendι (single k _ g) ⊗ₘ powLegs (𝟭 (TrivialVec k G)) coendι m X := Category.id_comp _
    refine ((congrArg (fun t => mat t ((PUnit.unit, PUnit.unit), p) (g', q')) e).trans
      (mat_tensorHom _ _ _ _)).trans ?_
    dsimp only
    rw [hp, mat_coendι]
    change (if PUnit.unit = PUnit.unit ∧ g = g' then (1 : k) else 0) * _ = _
    by_cases hg : g = g'
    · subst hg
      simp only [and_self, if_true, one_mul]
      by_cases hq : q = q'
      · subst hq; exact (if_pos rfl).trans (if_pos rfl).symm
      · exact (if_neg hq).trans (if_neg fun e => hq (congrArg Prod.snd e)).symm
    · rw [if_neg fun e => hg e.2, zero_mul]
      exact (if_neg fun e => hg (congrArg Prod.fst e)).symm

theorem sum_mat_powPoint (α : 𝟙_ (TrivialVec k G) ⟶ coendObj k (mulAbelianCocycles₃.toCocycle
    (1 : mulAbelianCocycles₃ G kˣ))) : ∀ m : ℕ,
    ∑ q, mat (powPoint α m) PUnit.unit q = (∑ g : G, mat α PUnit.unit g) ^ m
  | 0 => by
    show ∑ q : PUnit, mat (𝟙 (𝟙_ (TrivialVec k G))) PUnit.unit q = _
    simp
  | m + 1 => by
    rw [pow_succ', ← sum_mat_powPoint α m, Finset.sum_mul_sum]
    refine Eq.trans ?_ (Fintype.sum_prod_type (f := fun q : G × _ =>
      mat α PUnit.unit q.1 * mat (powPoint α m) PUnit.unit q.2))
    refine Finset.sum_congr rfl fun q _ => ?_
    show mat ((λ_ (𝟙_ (TrivialVec k G))).inv ≫ (α ⊗ₘ powPoint α m)) PUnit.unit q = _
    refine (mat_leftUnitor_inv_comp _ _ _ _).trans ?_
    rw [cocycle_one, Units.val_one, one_mul]
    exact mat_tensorHom _ _ _ _

/-- In graded vector spaces with trivial braiding the number of every framed link with `m`
components at `α = ∑ a_g e_g` is `(∑ a_g)^m`. -/
theorem linkNumber_eq {m : ℕ} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {hf : IsCutTangle f L}
    {hF : IsDualCoend (𝟭 (TrivialVec k G))
      (coendObj k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))) coendι}
    {Φ : BraidRep.tensorPow (coendObj k (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ G kˣ))) m ⟶ 𝟙_ (TrivialVec k G)}
    (hΦ : IsInducedMorphism (isRibbon_twist (1 : mulAbelianCocycles₃ G kˣ)) (𝟭 (TrivialVec k G))
        hF hf Φ)
    (α : 𝟙_ (TrivialVec k G) ⟶ coendObj k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃
        G kˣ))) :
    linkNumber (isRibbon_twist (1 : mulAbelianCocycles₃ G kˣ)) (𝟭 (TrivialVec k G)) hΦ α =
      (∑ g : G, mat α PUnit.unit g) ^ m • 𝟙 (𝟙_ (TrivialVec k G)) := by
  have hone : ∀ q, mat Φ q PUnit.unit = 1 := fun q => by
    obtain ⟨X, hX, p, hp⟩ := exists_mat_powLegs m q
    have hc : ∀ a b, mat (cTangleMorphism (isRibbon_twist (1 : mulAbelianCocycles₃ G kˣ)) hf X)
        a b = 1 :=
      ones_comp (ones_cutObjIso m X hX)
        (mat_eq_one_of_hasValue (vt := []) (Exists.choose_spec _) hf.1 (card_cutColours m X hX)
          (by simp))
        (card_listObj _ (card_cutColours m X hX))
    have e : mat (powLegs (𝟭 (TrivialVec k G)) coendι m X ≫ Φ) p PUnit.unit = 1 := by
      rw [hΦ X]
      exact ones_comp hc (ones_id card_unit) card_unit p _
    rw [mat_comp_apply] at e
    simpa [hp] using e
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  have e : linkNumber (isRibbon_twist (1 : mulAbelianCocycles₃ G kˣ)) (𝟭 (TrivialVec k G)) hΦ α =
      powPoint α m ≫ Φ := by
    show (𝟭 (TrivialVec k G)).preimage _ = _
    apply (𝟭 (TrivialVec k G)).map_injective
    rw [Functor.map_preimage]
    simp
  rw [e, mat_smul_apply, mat_id_apply_self, mul_one, mat_comp_apply, ← sum_mat_powPoint α m]
  exact Finset.sum_congr rfl fun q _ => by rw [hone, mul_one]

end Lyubashenko.TrivialBraiding
