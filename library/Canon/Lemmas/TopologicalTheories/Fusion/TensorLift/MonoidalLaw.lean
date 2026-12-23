/-
The cells over the joins of alpha induction are monoidal.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellMonoidal
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorMonoidality
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Composites
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Pairing

/-!
# The cells over joins are monoidal

The monoidality cells of a composite of two passings read as unitors along the comparison of the
two iterated commutations, and the lift cell of a composite is pasted from those of its factors, so
the cells over a join are monoidal.

* `FarTopology.Fusion.mergeIso_compMerge`: the interchange of the middle factors is that
  comparison.
* `FarTopology.Fusion.pairCell_monoidal`: the cells are monoidal.
-/

universe w₀ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c d : Q}

/-- A square with two of its sides replaced by equal ones. -/
def conjEq {f f₀ : a ⟶ b} {p' : b ⟶ d} {p : a ⟶ c} {g g₀ : c ⟶ d} (ef : f = f₀) (eg : g = g₀)
    (P : f₀ ≫ p' ≅ p ≫ g₀) : f ≫ p' ≅ p ≫ g :=
  whiskerRightIso (eqToIso ef) p' ≪≫ P ≪≫ whiskerLeftIso p (eqToIso eg).symm

/-- A square along reflexivities is itself. -/
theorem conjEq_rfl {f : a ⟶ b} {p' : b ⟶ d} {p : a ⟶ c} {g : c ⟶ d} (P : f ≫ p' ≅ p ≫ g) :
    conjEq rfl rfl P = P := by
  ext
  simp [conjEq]

/-- A cell that is heterogeneously a square reads as the square. -/
theorem core_reads_of_heq {F f f₀ : a ⟶ b} {t' p' : b ⟶ d} {t t₀ p : a ⟶ c}
    {G g g₀ : c ⟶ d} (R : F ≅ f) (L : G ≅ g) (T : t ≅ t₀) {E : t₀ ≅ p} {E' : t' ≅ p'}
    (et : t₀ = p) (et' : t' = p') (hE : E = eqToIso et) (hE' : E' = eqToIso et') (ef : f = f₀)
    (eg : g = g₀) {γ : F ≫ t' ≅ t ≫ G} {P : f₀ ≫ p' ≅ p ≫ g₀}
    (h : ((whiskerRightIso R.symm t' ≪≫ γ ≪≫ whiskerLeftIso t L) ≪≫
      whiskerRightIso T g).hom ≍ P.hom) :
    Reads γ.hom (readComp R E') (readComp (T ≪≫ E) L) (conjEq ef eg P).hom := by
  subst et et' ef eg hE hE'
  rw [conjEq_rfl, ← eq_of_heq h]
  simp [Reads, readComp, whisker_exchange]

/-- A square read further along a comparison of its first side. -/
theorem core_reads_sideChange {F f f₀ : a ⟶ b} {t' p' : b ⟶ d} {t p q : a ⟶ c}
    {G g g₀ : c ⟶ d} {R : F ≅ f} {L : G ≅ g} {T : t ≅ p} {E' : t' ≅ p'} {ef : f = f₀}
    {eg : g = g₀} {η : F ≫ t' ⟶ t ≫ G} {P : f₀ ≫ p' ≅ p ≫ g₀} {P' : f₀ ≫ p' ≅ q ≫ g₀}
    (h : Reads η (readComp R E') (readComp T L) (conjEq ef eg P).hom) {σ : q ≅ p}
    (hs : SquareComm P' P σ.hom (Iso.refl p').hom) :
    Reads η (readComp R E') (readComp (T ≪≫ σ.symm) L) (conjEq ef eg P').hom := by
  subst ef eg
  rw [conjEq_rfl] at h ⊢
  unfold SquareComm at hs
  rw [Iso.refl_hom, Bicategory.whiskerLeft_id, Category.id_comp] at hs
  unfold Reads at *
  simp only [readComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, Category.assoc] at h ⊢
  rw [← whisker_exchange, reassoc_of% h, hs]
  simp

/-- The pasting of replaced squares is the replaced pasting. -/
theorem core_paste_conjEq {P : Type u₂} [Bicategory.{w₂, v₂} P] (G : P ⥤ᵖ Q) {o o' : Q}
    {x y x' y' : P} {u u₀ : o ⟶ o'} {s : o' ⟶ G.obj x'} {t : o ⟶ G.obj x} {v v₀ : x ⟶ x'}
    {s₂ : x' ⟶ y'} {t₂ : x ⟶ y} {z z₀ : y ⟶ y'} (eu : u = u₀) (ev : v = v₀) (ez : z = z₀)
    (L₁ : u₀ ≫ s ≅ t ≫ G.map v₀) (L₂ : v₀ ≫ s₂ ≅ t₂ ≫ z₀) :
    (conjEq eu (congrArg G.map ez) (pasteNat L₁ (G.mapSquare L₂))).hom =
      (pasteNat (conjEq eu (congrArg G.map ev) L₁) (G.mapSquare (conjEq ev ez L₂))).hom := by
  subst eu ev ez
  rw [conjEq_rfl, conjEq_rfl, conjEq_rfl]

/-- Equalities of 1-morphisms in the two factors of a composite. -/
theorem core_readComp_eqToIso {P : Type u₂} [Bicategory.{w₂, v₂} P] (G : P ⥤ᵖ Q) {p q : P}
    {o : Q} {r r' : p ⟶ q} {s s' : G.obj q ⟶ o} (er : r = r') (es : s = s') :
    readComp (G.map₂Iso (eqToIso er)) (eqToIso es) =
      eqToIso (congrArg₂ (fun z z' => G.map z ≫ z') er es) := by
  subst er es
  ext
  simp [readComp]
  exact id_whiskerRight _ _

/-- Unitors read further along readings of the two factors. -/
theorem core_reads_passTensorUnitors {o p r : Q} {f f' x : o ⟶ p} {g g' y : p ⟶ r} {K : o ⟶ r}
    {A₁ : o ⟶ o} {A : p ⟶ p} {A₂ : r ⟶ r} {η : A₁ ≫ K ≫ A₂ ⟶ x ≫ A ≫ y} {a₁ : A₁ ≅ 𝟙 o}
    {e : K ≅ f ≫ g} {a₂ : A₂ ≅ 𝟙 r} {i : x ≅ f} {a₀ : A ≅ 𝟙 p} {j : y ≅ g}
    (h : Reads η (readComp a₁ (readComp e a₂)) (readComp i (readComp a₀ j))
      (passTensorCell f g)) (d₁ : f ≅ f') (d₂ : g ≅ g') :
    Reads η (readComp a₁ (readComp (e ≪≫ readComp d₁ d₂) a₂))
      (readComp (i ≪≫ d₁) (readComp a₀ (j ≪≫ d₂))) (passTensorCell f' g') := by
  have h' : Reads (passTensorCell f g)
      (readComp (Iso.refl (𝟙 o)) (readComp (readComp d₁ d₂) (Iso.refl (𝟙 r))))
      (readComp d₁ (readComp (Iso.refl (𝟙 p)) d₂)) (passTensorCell f' g') := by
    simp only [Reads, readComp, passTensorCell, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    calc
      _ = 𝟙 _ ⊗≫ (d₁.hom ▷ g ≫ f' ◁ d₂.hom) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  have := Reads.trans h h'
  simpa only [← readComp_trans, Iso.trans_refl] using this

/-- The interchange after a merging is the inverse of the interchange before a splitting. -/
theorem core_mergeIso_symm {o₀ o₁ o₂ o₅ o₃ o₄ : Q} {e₁ : o₀ ⟶ o₁} {e₂ : o₁ ⟶ o₂} {e₃ : o₂ ⟶ o₃}
    {e₄ : o₃ ⟶ o₄} {f₂ : o₁ ⟶ o₅} {f₃ : o₅ ⟶ o₃} {E : o₂ ⟶ o₄} {K : o₀ ⟶ o₅}
    (c : e₁ ≫ f₂ ≅ K) (N : f₂ ≫ f₃ ≅ e₂ ≫ e₃) (ν : E ≅ e₃ ≫ e₄) :
    readComp c.symm (Iso.refl (f₃ ≫ e₄)) ≪≫ mergeIso N ν =
      (whiskerLeftIso (e₁ ≫ e₂) ν ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso e₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso N.symm e₄ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso c (f₃ ≫ e₄)).symm := by
  ext
  simp only [mergeIso, readComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc,
    Bicategory.whiskerLeft_comp]

/-- Readings along equal 1-morphisms drop out of an interchange. -/
theorem core_mergeSubst (X G : Q ⥤ᵖ Q) {o p q r : Q} {r₁ : o ⟶ G.obj p} {r₂ : p ⟶ q}
    {q₂ : X.obj q ⟶ r} {s s' : X.obj (G.obj p) ⟶ G.obj (X.obj p)}
    {t t' : X.obj (G.obj q) ⟶ G.obj (X.obj q)} (es : s = s') (et : t = t') {r₀ : o ⟶ G.obj q}
    (i₀ : r₀ ≅ r₁ ≫ G.map r₂) {q₀ : X.obj (G.obj q) ⟶ G.obj r} (j₀ : q₀ ≅ t' ≫ G.map q₂)
    (N : X.map (G.map r₂) ≫ t ≅ s ≫ G.map (X.map r₂))
    (N' : X.map (G.map r₂) ≫ t' ≅ s' ≫ G.map (X.map r₂)) (hN : N.hom ≍ N'.hom) :
    readComp (X.map₂Iso (i₀ ≪≫
          readComp (eqToIso (rfl : r₁ = r₁)).symm
            (G.map₂Iso (eqToIso (rfl : r₂ = r₂))).symm) ≪≫
        X.mapComp r₁ (G.map r₂))
      (j₀ ≪≫ readComp (eqToIso et).symm (G.map₂Iso (eqToIso (rfl : q₂ = q₂))).symm) ≪≫
      mergeIso N (G.mapComp _ _) ≪≫
      readComp (readComp (X.map₂Iso (eqToIso (rfl : r₁ = r₁))) (eqToIso es))
        (G.map₂Iso (readComp (X.map₂Iso (eqToIso (rfl : r₂ = r₂)))
          (eqToIso (rfl : q₂ = q₂)))) =
    readComp (X.map₂Iso i₀) j₀ ≪≫
      readComp (X.mapComp r₁ (G.map r₂)) (Iso.refl (t' ≫ G.map q₂)) ≪≫
        mergeIso N' (G.mapComp _ _) := by
  subst es et
  obtain rfl : N = N' := Iso.ext (eq_of_heq hN)
  have hm : ∀ (H : Q ⥤ᵖ Q) {u v : Q} (z : u ⟶ v), H.map₂Iso (Iso.refl z) = Iso.refl _ :=
    fun H _ _ z => Iso.ext (H.map₂_id z)
  have hr : ∀ {u v z : Q} (f : u ⟶ v) (g : v ⟶ z),
      readComp (Iso.refl f) (Iso.refl g) = Iso.refl (f ≫ g) := fun f g => Iso.ext (by simp)
  simp only [eqToIso_refl, hm, Iso.refl_symm, hr, Iso.trans_refl]
  rw [← Iso.trans_assoc (readComp (X.map₂Iso i₀) j₀), ← readComp_trans, Iso.trans_refl]

/-- An isomorphism undone after a reading. -/
theorem core_trans_symm {p q : Q} {f g g' : p ⟶ q} (r : f ≅ g) (i : g ≅ g') :
    (r ≪≫ i) ≪≫ i.symm = r := by
  simp

/-- An image of a further reading. -/
theorem core_map₂_trans {P : Type u₂} [Bicategory.{w₂, v₂} P] (G : P ⥤ᵖ Q) {p q : P}
    {z z' z'' : p ⟶ q} {T : G.obj p ⟶ G.obj q} (t : T ≅ G.map z) (i : z ≅ z') (j : z' ≅ z'') :
    (t ≪≫ G.map₂Iso i) ≪≫ G.map₂Iso j = t ≪≫ G.map₂Iso (i ≪≫ j) := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Category.assoc]

end Plain

section Merge

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  {A : ModuleTwoCategory MC M} (F G : ModuleTwoFunctor A A) (x y : C) (m : M)

/-- **The interchange of the middle factors is the comparison of iterated commutations.** -/
theorem mergeIso_compMerge :
    readComp ((A.actBy x).mapComp (G.χApp y (F.obj m)) (G.map (F.χApp y m)))
        (Iso.refl (G.χApp x (F.obj (A.actObj y m)) ≫ G.map (F.χApp x (A.actObj y m)))) ≪≫
      mergeIso (G.χNat (𝟙 x) (F.χApp y m)) (G.mapComp _ _) = (compMerge F G x y m).symm := by
  have hc : (A.actBy x).mapComp (G.χApp y (F.obj m)) (G.map (F.χApp y m)) =
      (A.mergeRight x (G.χApp y (F.obj m)) (G.map (F.χApp y m))).symm :=
    congrArg Iso.symm (A.actBy_mapComp x _ _)
  rw [hc]
  exact core_mergeIso_symm (Q := M) _ _ _

/-- The readings of the families of two passings at a composite are the comparison of iterated
commutations. -/
theorem mergeIso_passing {σ : G.toPseudofunctor.comp (A.actBy x) ⟶
      (A.actBy x).comp G.toPseudofunctor} (hσ : σ = passTrans G x)
    {r₁ : A.actObj y (G.obj (F.obj m)) ⟶ G.obj (A.actObj y (F.obj m))}
    (e₁ : r₁ = G.χApp y (F.obj m)) {r₂ : A.actObj y (F.obj m) ⟶ F.obj (A.actObj y m)}
    (e₂ : r₂ = F.χApp y m)
    {q₂ : A.actObj x (F.obj (A.actObj y m)) ⟶ F.obj (A.actObj x (A.actObj y m))}
    (e₃ : q₂ = F.χApp x (A.actObj y m))
    (e₄ : σ.app (A.actObj y (F.obj m)) = G.χApp x (A.actObj y (F.obj m)))
    (e₅ : σ.app (F.obj (A.actObj y m)) = G.χApp x (F.obj (A.actObj y m)))
    {r₀ : A.actObj y (G.obj (F.obj m)) ⟶ G.obj (F.obj (A.actObj y m))}
    (i₀ : r₀ ≅ G.χApp y (F.obj m) ≫ G.map (F.χApp y m))
    {q₀ : A.actObj x (G.obj (F.obj (A.actObj y m))) ⟶
      G.obj (F.obj (A.actObj x (A.actObj y m)))}
    (j₀ : q₀ ≅ G.χApp x (F.obj (A.actObj y m)) ≫ G.map (F.χApp x (A.actObj y m))) :
    readComp ((A.actBy x).map₂Iso (i₀ ≪≫
          readComp (eqToIso e₁).symm (G.toPseudofunctor.map₂Iso (eqToIso e₂)).symm) ≪≫
        (A.actBy x).mapComp r₁ (G.map r₂))
      (j₀ ≪≫ readComp (eqToIso e₅).symm (G.toPseudofunctor.map₂Iso (eqToIso e₃)).symm) ≪≫
      mergeIso (σ.naturality r₂) (G.mapComp _ _) ≪≫
      readComp (readComp ((A.actBy x).map₂Iso (eqToIso e₁)) (eqToIso e₄))
        (G.toPseudofunctor.map₂Iso
          (readComp ((A.actBy x).map₂Iso (eqToIso e₂)) (eqToIso e₃))) =
    readComp ((A.actBy x).map₂Iso i₀) j₀ ≪≫ (compMerge F G x y m).symm := by
  rw [← mergeIso_compMerge F G x y m]
  subst hσ e₁ e₂ e₃
  exact core_mergeSubst (Q := M) (A.actBy x) G.toPseudofunctor e₄ e₅ i₀ j₀
    ((passTrans G x).naturality (F.χApp y m)) (G.χNat (𝟙 x) (F.χApp y m)) HEq.rfl

end Merge

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k} {x y : B}
  {h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}
  {h₂ : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y)}
  {h₃ : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y))}
  {χ : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ⟶
      (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y)}

/-- The composite family of two passings at an object, as two successive commutations. -/
def readPassPair (hx : IsPassing H k hlin x h) (hy : IsPassing H k hlin y h₂)
    (X : LinearModuleEnd k (algModule MB μ η)) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (tensorFamily h h₂ X).hom.trans.app m ≅
      (algModule MB μ η).actHom (𝟙 x) (X.1.χApp y m) ≫
        X.1.χApp x ((algModule MB μ η).actObj y m) :=
  OppEnd.readTensorFamily k (algModule MB μ η) h h₂ X m ≪≫
    readComp (((alphaPseudo (μ := μ) (η := η) H k hlin).obj x).1.toPseudofunctor.map₂Iso
      (hy.appIso X m)) (hx.appIso X ((algModule MB μ η).actObj y m))

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The cell over a join reads as the lift cell. -/
theorem reads_pairCell_conj (hx : IsPassing H k hlin x h) (hy : IsPassing H k hlin y h₂)
    (hp : IsPassing H k hlin (MB.tensorObj x y) h₃) (hχ : IsPairing H k hlin x y χ)
    (X : LinearModuleEnd k (algModule MB μ η)) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    Reads (cellApp k (algModule MB μ η) (pairCell hx hy hp hχ X).hom m)
      (readComp (OppEnd.readRight k (algModule MB μ η) χ X m) (hp.appIso X m))
      (readComp (readPassPair hx hy X m) (OppEnd.readLeft k (algModule MB μ η) X χ m))
      (conjEq (congrArg (fun t => t.app (X.1.obj m)) hχ.trans_eq)
        (congrArg X.1.map (congrArg (fun t => t.app m) hχ.trans_eq))
        (liftCell X.1 x y m)).hom := by
  exact core_reads_of_heq (Q := (endMonad MB.toTensorAssociator μ η).Alg)
    (γ := cellIso k (algModule MB μ η) (pairCell hx hy hp hχ X) m)
    (P := liftCell X.1 x y m) (E' := hp.appIso X m)
    (E := readComp (((alphaPseudo (μ := μ) (η := η) H k hlin).obj x).1.toPseudofunctor.map₂Iso
      (hy.appIso X m)) (hx.appIso X ((algModule MB μ η).actObj y m)))
    (OppEnd.readRight k (algModule MB μ η) χ X m) (OppEnd.readLeft k (algModule MB μ η) X χ m)
    (OppEnd.readTensorFamily k (algModule MB μ η) h h₂ X m)
    (congrArg₂ (fun z z' => (algModule MB μ η).actHom (𝟙 x) z ≫ z')
      (congrArg (fun t => t.app m) (hy.trans_eq X))
      (congrArg (fun t => t.app ((algModule MB μ η).actObj y m)) (hx.trans_eq X)))
    (congrArg (fun t => t.app m) (hp.trans_eq X))
    (core_readComp_eqToIso (Q := (endMonad MB.toTensorAssociator μ η).Alg)
      (P := (endMonad MB.toTensorAssociator μ η).Alg) _ _ _) rfl _ _
    (cellSquare_pairCell hx hy hp hχ X m)

set_option maxHeartbeats 1000000 in
omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The cells over a join are monoidal.** -/
theorem pairCell_monoidal (hx : IsPassing H k hlin x h) (hy : IsPassing H k hlin y h₂)
    (hp : IsPassing H k hlin (MB.tensorObj x y) h₃) (hχ : IsPairing H k hlin x y χ)
    {Rx : ∀ X Y, MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h X Y}
    {Ry : ∀ X Y, MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h₂ X Y}
    {Rp : ∀ X Y, MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h₃ X Y}
    (hRx : HasPassingMonoidality hx Rx) (hRy : HasPassingMonoidality hy Ry)
    (hRp : HasPassingMonoidality hp Rp) :
    CellMonoidal (tensorMonoidality (OppEnd.monoidal k (algModule MB μ η)).pentagonator Rx Ry) Rp
      (pairCell hx hy hp hχ) := by
  intro X Y
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m => ?_))
  let A := algModule MB μ η
  let S := (OppEnd.monoidal k A).toTensorAssociator
  let ay := (alphaPseudo (μ := μ) (η := η) H k hlin).obj y
  let d₁ := readComp (((alphaPseudo (μ := μ) (η := η) H k hlin).obj x).1.toPseudofunctor.map₂Iso
    (hy.appIso X (Y.1.obj m))) (hx.appIso X (A.actObj y (Y.1.obj m)))
  let d₂ := readComp (((alphaPseudo (μ := μ) (η := η) H k hlin).obj x).1.toPseudofunctor.map₂Iso
    (hy.appIso Y m)) (hx.appIso Y (A.actObj y m))
  have hh := core_reads_passTensorUnitors (Q := (endMonad MB.toTensorAssociator μ η).Alg)
    (hRx X Y (ay.1.obj m)) (hx.appIso X (Y.1.obj (ay.1.obj m))).symm
    (X.1.toPseudofunctor.map₂Iso (hx.appIso Y (ay.1.obj m))).symm
  have hg := core_reads_passTensorUnitors (Q := (endMonad MB.toTensorAssociator μ η).Alg)
    (hRy X Y m) (hy.appIso X (Y.1.obj m)).symm
    (X.1.toPseudofunctor.map₂Iso (hy.appIso Y m)).symm
  have hR₀ := core_reads_passTensorUnitors (Q := (endMonad MB.toTensorAssociator μ η).Alg)
    (OppEnd.reads_tensorMonoidality k A h h₂ X Y m Rx Ry _ _
      (core_reads_congr hh rfl (congrArg₂ readComp (core_trans_symm _ _)
        (congrArg₂ readComp rfl (core_trans_symm _ _))))
      (core_reads_congr hg rfl (congrArg₂ readComp (core_trans_symm _ _)
        (congrArg₂ readComp rfl (core_trans_symm _ _)))))
    d₁ (X.1.toPseudofunctor.map₂Iso d₂)
  have hm := mergeIso_passing Y.1 X.1 x y m (hx.trans_eq X)
    (congrArg (fun t => t.app (Y.1.obj m)) (hy.trans_eq X))
    (congrArg (fun t => t.app m) (hy.trans_eq Y))
    (congrArg (fun t => t.app (A.actObj y m)) (hx.trans_eq Y))
    (congrArg (fun t => t.app (A.actObj y (Y.1.obj m))) (hx.trans_eq X))
    (congrArg (fun t => t.app (Y.1.obj (A.actObj y m))) (hx.trans_eq X))
    (hy.appIso (S.tensorObj X Y) m) (hx.appIso (S.tensorObj X Y) (A.actObj y m))
  have hR := core_reads_congr hR₀
    (congrArg₂ readComp rfl (congrArg₂ readComp
      (show _ = readPassPair hx hy (S.tensorObj X Y) m ≪≫ (compMerge Y.1 X.1 x y m).symm from
        ((Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·) ((Iso.trans_assoc _ _ _).trans hm))).trans
          (Iso.trans_assoc _ _ _).symm) rfl))
    (congrArg₂ readComp (Iso.trans_assoc _ _ _)
      (congrArg₂ readComp rfl (core_map₂_trans X.1.toPseudofunctor _ _ _)))
  exact OppEnd.cellMonoidal_at k A (pairCell hx hy hp hχ) X Y m
    (readPassPair hx hy X (Y.1.obj m)) (hp.appIso X (Y.1.obj m))
    (readPassPair hx hy Y m) (hp.appIso Y m) _ (hp.appIso _ m)
    (reads_pairCell_conj hx hy hp hχ X (Y.1.obj m)) (reads_pairCell_conj hx hy hp hχ Y m)
    (core_reads_sideChange (reads_pairCell_conj hx hy hp hχ (S.tensorObj X Y) m)
      (liftCell_comp Y.1 X.1 x y m))
    hR (hRp X Y m)
    (core_paste_conjEq X.1.toPseudofunctor _ _ _ (liftCell X.1 x y (Y.1.obj m))
      (liftCell Y.1 x y m))

end FarTopology.Fusion
