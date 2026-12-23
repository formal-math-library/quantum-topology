import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.IntervalRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RightExtension.Main
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# The cut of the cellular maps at a vertex

The cellular maps into `k`, times parameters, are cut at a vertex `m` in one direction into those
with values before and those with values after it. In a monoidal quasicategory such a cut has
Segal corners: the cells of a cellular map lie before or after `m`.

## Main results

* `Canon.isCut_cellular`
* `Canon.EnMonoidalQuasicategory.hasSegalCorners_cellular`
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

open NerveReflection (IsReflection)
open MultiSimplex CornerVertex

variable {n : ℕ} (k : MultiSimplex n) (Q : Type) [SmallCategory Q]

/-- The forgetful functor from cellular maps into `k` times parameters to multi-simplices. -/
abbrev cutBase : (CellularOver k)ᵒᵖ × Q ⥤ (MultiSimplex n)ᵒᵖ :=
  CategoryTheory.Prod.fst _ _ ⋙ ((cellularOver k).ι ⋙ Over.forget k).op

variable {k Q} (i : Fin n) (m : Fin ((k i).len + 1))

/-- The values in direction `i` are in a set. -/
def cutPart (J : Set (Fin ((k i).len + 1))) (y : (CellularOver k)ᵒᵖ × Q) : Prop :=
  ValuesIn i J y.1.unop

/-- The part before `m`. -/
abbrev cutBefore : (CellularOver k)ᵒᵖ × Q → Prop := cutPart i (Set.Iic m)

/-- The part after `m`. -/
abbrev cutAfter : (CellularOver k)ᵒᵖ × Q → Prop := cutPart i (Set.Ici m)

omit [SmallCategory Q] in
theorem cutMid_eq : cutMid (cutBefore (Q := Q) i m) (cutAfter i m) =
    cutPart i (Set.Iic m ∩ Set.Ici m) :=
  funext fun _ ↦ propext ⟨fun h t ↦ ⟨h.1 t, h.2 t⟩, fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ (h t).2⟩⟩

variable {i m}

/-- An arrow of cellular maps at a fixed parameter. -/
abbrev withParam {d d' : (CellularOver k)ᵒᵖ} (η : d ⟶ d') (q : Q) :
    ((d, q) : (CellularOver k)ᵒᵖ × Q) ⟶ (d', q) :=
  (η, 𝟙 q)

/-- An object reflects into a part given by a convex set by an inert map, the same for all
parameters. -/
theorem exists_cutPart_reflection_fst {J : Set (Fin ((k i).len + 1))} (hJ : J.OrdConnected)
    {y z : (CellularOver k)ᵒᵖ × Q} (hz : cutPart i J z) (f : y.1 ⟶ z.1) :
    ∃ (L : (CellularOver k)ᵒᵖ) (η : y.1 ⟶ L),
      (∀ q : Q, IsReflection (cutPart i J) (withParam η q)) ∧
      IsInert η.unop.hom.left ∧
      ∀ w, ValuesIn i J w → ∀ g : y.1 ⟶ op w, ∃ a : L ⟶ op w, η ≫ a = g := by
  obtain ⟨L, ι, hL, hι, huniv⟩ := exists_restriction hJ y.1.unop
    ⟨(f.unop.hom.left i).toOrderHom 0, by
      have := hz 0
      rw [← Over.w f.unop.hom] at this
      exact this⟩
  refine ⟨op L, ι.op, fun q ↦ ⟨hL, fun w hw ↦ ⟨fun a b e ↦ ?_, fun g ↦ ?_⟩⟩, hι,
    fun w hw g ↦ ?_⟩
  · refine Prod.ext (Quiver.Hom.unop_inj ((huniv _ hw).1 ?_)) ?_
    · exact congrArg (fun h ↦ h.1.unop) e
    · have := congrArg (fun h ↦ h.2) e
      exact (Category.id_comp _).symm.trans (this.trans (Category.id_comp _))
  · obtain ⟨a, ha⟩ := (huniv _ hw).2 g.1.unop
    exact ⟨(a.op, g.2), Prod.ext (congrArg Quiver.Hom.op ha) (Category.id_comp _)⟩
  · obtain ⟨a, ha⟩ := (huniv w hw).2 g.unop
    exact ⟨a.op, congrArg Quiver.Hom.op ha⟩

/-- An object reflects into a part given by a convex set by an inert map, keeping the parameter. -/
theorem exists_cutPart_reflection {J : Set (Fin ((k i).len + 1))} (hJ : J.OrdConnected)
    {y z : (CellularOver k)ᵒᵖ × Q} (hz : cutPart i J z) (f : y ⟶ z) :
    ∃ (L : (CellularOver k)ᵒᵖ × Q) (η : y ⟶ L), IsReflection (cutPart i J) η ∧
      IsInert η.1.unop.hom.left :=
  let ⟨L, η, hη, hi, _⟩ := exists_cutPart_reflection_fst hJ hz f.1
  ⟨(L, y.2), withParam η y.2, hη y.2, hi⟩

variable (i m)

/-- The cellular maps into `k` times parameters are cut at a vertex. -/
theorem isCut_cellular (hQ : ∀ {a b : Q} (e : a ≅ b), ∃ h : a = b, e.hom = eqToHom h) :
    IsReflectiveCut (cutBefore (Q := Q) i m) (cutAfter i m) where
  mem_left f h := ValuesIn.of_hom f.1.unop h
  mem_right f h := ValuesIn.of_hom f.1.unop h
  exists_reflection_left _ hz f :=
    let ⟨L, η, hη, _⟩ := exists_cutPart_reflection Set.ordConnected_Iic hz f
    ⟨L, η, hη⟩
  exists_reflection_right _ hz f :=
    let ⟨L, η, hη, _⟩ := exists_cutPart_reflection Set.ordConnected_Ici hz f
    ⟨L, η, hη⟩
  exists_reflection_mid _ hz f := by
    rw [cutMid_eq] at hz ⊢
    obtain ⟨L, η, hη, -⟩ := exists_cutPart_reflection
      (Set.ordConnected_Iic.inter Set.ordConnected_Ici) hz f
    exact ⟨L, η, hη⟩
  exists_hom_mid {y} hl hr := by
    classical
    let ψ := y.1.unop
    obtain ⟨a, ha⟩ := not_forall.1 hr
    obtain ⟨b, hb⟩ := not_forall.1 hl
    have he : ∃ t, m ≤ (ψ.obj.hom i).toOrderHom t := ⟨b, (not_le.1 hb).le⟩
    let t := Fin.find _ he
    have hv : (ψ.obj.hom i).toOrderHom t = m := by
      refine le_antisymm ?_ (Fin.find_spec he)
      rcases Fin.eq_zero_or_eq_succ t with h0 | ⟨t', ht'⟩
      · exact absurd ((Fin.find_spec he).trans
          ((ψ.obj.hom i).toOrderHom.monotone (h0.le.trans (Fin.zero_le a)))) ha
      · have h₁ := Fin.find_min he (ht' ▸ Fin.castSucc_lt_succ : t'.castSucc < t)
        have h₂ := ψ.property i t'
        rw [not_le, Fin.lt_def] at h₁
        rw [ht', Fin.le_def]
        omega
    obtain ⟨z, f, hf⟩ := exists_hom_vertex ψ i t
    refine ⟨(op z, y.2), ⟨fun s ↦ ?_, fun s ↦ ?_⟩, ⟨(f.op, 𝟙 _)⟩⟩
    · exact ((hf s).trans hv).le
    · exact ((hf s).trans hv).ge
  left_notMem_right {y L η} _ hr hη hL := by
    obtain ⟨a, ha⟩ := not_forall.1 hr
    obtain ⟨z, f, hf⟩ := exists_hom_vertex y.1.unop i a
    obtain ⟨g, -⟩ := (hη.2 (op z, y.2) fun s ↦ (hf s).le.trans (not_le.1 ha).le).2 (f.op, 𝟙 _)
    exact ha ((hf 0).symm ▸ ValuesIn.of_hom g.1.unop hL 0)
  right_notMem_left {y R η} hl _ hη hR := by
    obtain ⟨a, ha⟩ := not_forall.1 hl
    obtain ⟨z, f, hf⟩ := exists_hom_vertex y.1.unop i a
    obtain ⟨g, -⟩ := (hη.2 (op z, y.2) fun s ↦ (not_le.1 ha).le.trans (hf s).ge).2 (f.op, 𝟙 _)
    exact ha ((hf 0).symm ▸ ValuesIn.of_hom g.1.unop hR 0)
  eq_of_iso {y z} e := by
    obtain ⟨⟨⟨⟨l, ⟨⟨⟩⟩, f⟩, hf⟩⟩, a⟩ := y
    obtain ⟨⟨⟨⟨l', ⟨⟨⟩⟩, f'⟩, hf'⟩⟩, b⟩ := z
    obtain ⟨(h₂ : a = b), e₂⟩ := hQ ((CategoryTheory.Prod.snd _ _).mapIso e)
    let e₁ := ((CategoryTheory.Prod.fst _ _).mapIso e).unop
    have : IsIso e₁.hom.hom.left :=
      inferInstanceAs (IsIso (((cellularOver k).ι ⋙ Over.forget k).mapIso e₁).hom)
    obtain ⟨h₁, e₁'⟩ := eq_eqToHom_of_isIso e₁.hom.hom.left
    subst h₂
    obtain rfl : l' = l := h₁
    obtain rfl : f' = f := by
      have w : e.hom.1.unop.hom.left ≫ f = f' := Over.w e.hom.1.unop.hom
      rw [show e.hom.1.unop.hom.left = 𝟙 l' from e₁'] at w
      exact w.symm.trans (Category.id_comp f)
    exact ⟨rfl, Prod.ext (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (Over.OverMorphism.ext e₁'))) e₂⟩

variable {i m}

/-- Reflections into the parts are inert. -/
theorem isInert_cut_reflection (hQ : ∀ {a b : Q} (e : a ≅ b), ∃ h : a = b, e.hom = eqToHom h)
    {P : (CellularOver k)ᵒᵖ × Q → Prop}
    (hP : IsReflectiveCut.IsPart (cutBefore i m) (cutAfter i m) P)
    {y L : (CellularOver k)ᵒᵖ × Q} {η : y ⟶ L} (hη : IsReflection P η) :
    IsInert η.1.unop.hom.left := by
  obtain ⟨J, hJ, rfl⟩ : ∃ J : Set (Fin ((k i).len + 1)), J.OrdConnected ∧ P = cutPart i J := by
    rcases hP with rfl | rfl | rfl
    exacts [⟨_, Set.ordConnected_Iic, rfl⟩, ⟨_, Set.ordConnected_Ici, rfl⟩,
      ⟨_, Set.ordConnected_Iic.inter Set.ordConnected_Ici, cutMid_eq i m⟩]
  obtain ⟨L', η', hη', hi⟩ := exists_cutPart_reflection hJ hη.1 η
  have e := (isCut_cellular i m hQ).reflection_unique hη hη'
  exact (congrArg (fun a : Arrow ((CellularOver k)ᵒᵖ × Q) ↦ IsInert a.hom.1.unop.hom.left) e).mpr hi

/-- The cells sent into a part are those of the reflection into it. -/
theorem range_cellImage {J : Set (Fin ((k i).len + 1))} {y L : (CellularOver k)ᵒᵖ × Q} {η : y ⟶ L}
    (hη : IsReflection (cutPart i J) η) (hi : IsInert η.1.unop.hom.left) :
    Set.range (cellImage hi) = {c | ValuesIn i J (cellObject y.1.unop c)} := by
  ext c
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨d, rfl⟩
    let f : cellObject y.1.unop (cellImage hi d) ⟶ L.1.unop := ObjectProperty.homMk
      (Over.homMk (cellMap d) ((congrArg (cellMap d ≫ ·) (Over.w η.1.unop.hom).symm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ y.1.unop.obj.hom) (cellMap_cellImage hi d)))))
    exact ValuesIn.of_hom f hη.1
  · obtain ⟨g, hg⟩ := (hη.2 (op (cellObject y.1.unop c), y.2) hc).2
      ((ObjectProperty.homMk (Over.homMk (cellMap c) rfl) : cellObject _ c ⟶ y.1.unop).op, 𝟙 _)
    exact exists_cellImage_eq hi (e := g.1.unop.hom.left)
      (congrArg (fun h : y ⟶ _ ↦ h.1.unop.hom.left) hg)

variable (i m) in
/-- A cell of a cellular map lies before or after the vertex. -/
theorem valuesIn_cellObject (ψ : CellularOver k) (c : Cell ψ.obj.left) :
    ValuesIn i (Set.Iic m) (cellObject ψ c) ∨ ValuesIn i (Set.Ici m) (cellObject ψ c) := by
  let v : Fin 2 → Fin ((k i).len + 1) := fun t ↦ ((cellObject ψ c).obj.hom i).toOrderHom t
  by_cases h : m ≤ v 0
  · exact Or.inr fun (t : Fin 2) ↦ (h.trans (((cellObject ψ c).obj.hom i).toOrderHom.monotone
      (Fin.zero_le t)) :)
  · refine Or.inl fun (t : Fin 2) ↦ ?_
    have h₁ : (v 1 : ℕ) ≤ v 0 + 1 := (cellObject ψ c).property i (0 : Fin 1)
    rw [not_le, Fin.lt_def] at h
    refine le_trans (((cellObject ψ c).obj.hom i).toOrderHom.monotone (Fin.le_last t))
      (Fin.le_def.2 ?_)
    show (v 1 : ℕ) ≤ m
    omega

variable (i m)

/-- In a monoidal quasicategory the cut of the cellular maps has Segal corners. -/
theorem EnMonoidalQuasicategory.hasSegalCorners_cellular (C : EnMonoidalQuasicategory.{u} n)
    (hQ : ∀ {a b : Q} (e : a ≅ b), ∃ h : a = b, e.hom = eqToHom h) :
    IsReflectiveCut.HasSegalCorners (cutBefore (Q := Q) i m) (cutAfter i m) (cutBase k Q)
      C.diagram := by
  intro y U
  let ψ := y.1.unop
  let Kl : Set (Cell ψ.obj.left) := {c | ValuesIn i (Set.Iic m) (cellObject ψ c)}
  let Kr : Set (Cell ψ.obj.left) := {c | ValuesIn i (Set.Ici m) (cellObject ψ c)}
  have hle : ∀ a : CornerVertex 0, pre 0 ≤ a := fun a ↦
    ⟨Fin.zero_le _, fun h ↦ by cases h.1⟩
  let g : ∀ a : CornerVertex 0, (U.obj a).1.unop.obj.left ⟶ ψ.obj.left :=
    fun a ↦ (U.map (hle a)).1.unop.hom.left
  have hg : ∀ a, ∃ hi : IsInert (g a), Set.range (cellImage hi) = cells Kl Kr a := fun a ↦ by
    have key : ∀ {J : Set (Fin ((k i).len + 1))}
        (_ : IsReflection (cutPart i J) (U.map (hle a)))
        (_ : IsReflectiveCut.IsPart (cutBefore (Q := Q) i m) (cutAfter i m) (cutPart i J)),
        ∃ hi : IsInert (g a), Set.range (cellImage hi) =
          {c | ValuesIn i J (cellObject ψ c)} := fun hη hP ↦
      ⟨isInert_cut_reflection hQ hP hη, range_cellImage hη _⟩
    cases a with
    | pre j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      have e : g (pre 0) = 𝟙 _ := by
        show ((ComposableArrows.mk₀ y).map (homOfLE le_rfl)).1.unop.hom.left = _
        rw [show homOfLE (le_refl (0 : Fin 1)) = 𝟙 _ from rfl,
          (ComposableArrows.mk₀ y).map_id]
        rfl
      have hi : IsInert (g (pre 0)) := fun j t ↦ by rw [e]; rfl
      refine ⟨hi, Set.eq_univ_of_forall fun c ↦ exists_cellImage_eq hi (e := cellMap c) ?_⟩
      rw [e]
      exact Category.comp_id _
    | left =>
      refine key (J := Set.Iic m) ?_ (Or.inl rfl)
      show IsReflection _ ((ComposableArrows.mk₀ y).map (homOfLE (le_refl (Fin.last 0))) ≫ U.ηL)
      rw [IsReflectiveCut.Units.map_last]
      exact U.left
    | right =>
      refine key (J := Set.Ici m) ?_ (Or.inr (Or.inl rfl))
      show IsReflection _ ((ComposableArrows.mk₀ y).map (homOfLE (le_refl (Fin.last 0))) ≫ U.ηR)
      rw [IsReflectiveCut.Units.map_last]
      exact U.right
    | mid =>
      obtain ⟨hi, hr⟩ := key (J := Set.Iic m ∩ Set.Ici m) (by
        show IsReflection _
          ((ComposableArrows.mk₀ y).map (homOfLE (le_refl (Fin.last 0))) ≫ U.ηL ≫ U.gL)
        rw [IsReflectiveCut.Units.map_last, ← cutMid_eq]
        exact U.mid) (Or.inr (Or.inr (cutMid_eq i m).symm))
      exact ⟨hi, hr.trans (Set.ext fun c ↦
        ⟨fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ (h t).2⟩, fun h t ↦ ⟨h.1 t, h.2 t⟩⟩)⟩
  choose hi hrange using hg
  let e : ∀ a, Cell (U.obj a).1.unop.obj.left ≃ cells Kl Kr a := fun a ↦
    (Equiv.ofInjective _ (cellImage_injective (hi a))).trans (Equiv.setCongr (hrange a))
  have he : ∀ a (c : cells Kl Kr a), cellMap ((e a).symm c) ≫ g a = cellMap c.1 := fun a c ↦
    (cellMap_cellImage (hi a) _).trans (congrArg cellMap
      (congrArg Subtype.val ((e a).apply_symm_apply c)))
  let comp : ∀ (a : CornerVertex 0) (c : cells Kl Kr a),
      C.diagram.obj ((cutBase k Q).obj (U.functor.obj a)) ⟶ C.underlying :=
    fun a c ↦ C.diagram.map (cellMap ((e a).symm c)).op
  let φ : U.functor ⋙ cutBase k Q ⋙ C.diagram ⟶ cellProduct Kl Kr fun _ ↦ C.underlying :=
    { app := fun a ↦ Pi.lift (comp a)
      naturality := fun a b h ↦ Pi.hom_ext _ _ fun c ↦ by
        simp only [cellProduct, Category.assoc, Pi.lift_π]
        refine ((C.diagram.map_comp _ _).symm.trans (congrArg C.diagram.map ?_))
        refine Quiver.Hom.unop_inj ((hi a).cancel ?_)
        refine Eq.trans ?_ (he a _).symm
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (he b c))
        refine congrArg (cellMap _ ≫ ·) ?_
        exact (congrArg (fun f : U.obj (pre 0) ⟶ U.obj b ↦ f.1.unop.hom.left)
          (U.functor.map_comp (homOfLE (hle a)) h)).symm }
  refine ⟨Cell ψ.obj.left, fun _ ↦ C.underlying, Kl, Kr, φ, fun _ ↦ C.isQuasicategory _,
    valuesIn_cellObject i m ψ, fun a ↦ ?_⟩
  let w := Pi.whiskerEquiv (e a)
    (f := fun _ ↦ C.underlying) (g := fun _ : cells Kl Kr a ↦ C.underlying) fun _ ↦ Iso.refl _
  have heq : φ.app a = Pi.lift (fun d : Cell (U.obj a).1.unop.obj.left ↦
      C.diagram.map (cellMap d).op) ≫ w.hom := Pi.hom_ext _ _ fun c ↦ by
    simp only [φ, w, comp, Pi.whiskerEquiv, Pi.map', Iso.refl_hom, Category.comp_id, Pi.lift_π]
    symm
    refine (Category.assoc _ _ _).trans ?_
    erw [Pi.lift_π, Pi.lift_π]
    rfl
  rw [heq]
  have : SSet.Quasicategory (C.diagram.obj ((cutBase k Q).obj (U.functor.obj a))) :=
    C.isQuasicategory _
  have : SSet.Quasicategory (C.diagram.obj (op (U.obj a).1.unop.obj.left)) := C.isQuasicategory _
  have : SSet.Quasicategory (∏ᶜ fun _ : cells Kl Kr a ↦ C.underlying) :=
    @SSet.quasicategory_pi _ _ _ fun _ ↦ C.isQuasicategory _
  exact ((C.segal _).comp_isIso w.hom).hasHomotopyLifts

end Canon
