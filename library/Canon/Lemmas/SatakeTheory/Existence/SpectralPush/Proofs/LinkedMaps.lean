import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.LinkedPush

/-!
# Linked families of an affine map have compact units

Let `π : P ⟶ B` be an affine left fibration, as the point over the classifying space of an affine
group.  The linked families of points of `P`, one for each of finitely many labels, map to those of
points of `B`.  This map has compact units.  It is affine only where each pair of labels is linked
everywhere or nowhere; over other affine parameters its source is glued from affine parts.

## Main results

* `SatakeTheory.exists_affine_lifts`: families of lifts along an affine left fibration are affine.
* `SatakeTheory.hasCompactUnits_linkedFamilies_map`: the statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.FamilySheaves
open DerivedGeometry
open scoped Cardinal

noncomputable section

namespace SatakeTheory

/-- **Families of lifts along an affine left fibration** are affine over the parameters. -/
theorem exists_affine_lifts {S P B U : SSet.{u}} [Quasicategory S] {π : P ⟶ B}
    (hπ : leftFibrations π) (haff : IsAffineMorphism π) {b : B ⟶ S} (hb : leftFibrations b)
    {v : U ⟶ S} (hv : leftFibrations v) (J : Type) [Finite J] (m : J → (U ⟶ B))
    (hm : ∀ j, m j ≫ b = v) :
    ∃ (Q : SSet.{u}) (f : Q ⟶ U) (t : J → (Q ⟶ P)), leftFibrations f ∧ IsAffineMorphism f ∧
      (∀ j, t j ≫ π = f ≫ m j) ∧ ∀ {n : SimplexCategoryᵒᵖ} (x : U.obj n) (p : J → P.obj n),
        (∀ j, π.app n (p j) = (m j).app n x) →
          ∃! z : Q.obj n, f.app n z = x ∧ ∀ j, (t j).app n z = p j := by
  have := hv.innerFibration
  have : Quasicategory U := quasicategory_of_innerFibration v
  induction J using Finite.induction_empty_option with
  | of_equiv e h =>
    obtain ⟨Q, f, t, hf, hfa, ht, hQ⟩ := h (fun j => m (e j)) fun j => hm _
    refine ⟨Q, f, fun j => t (e.symm j), hf, hfa, fun j => ?_, fun x p hp => ?_⟩
    · rw [ht, e.apply_symm_apply]
    · obtain ⟨z, ⟨hz, hzp⟩, hu⟩ := hQ x (fun j => p (e j)) fun j => hp _
      exact ⟨z, ⟨hz, fun j => (hzp _).trans (congrArg p (e.apply_symm_apply j))⟩,
        fun y hy => hu y ⟨hy.1, fun j => Eq.trans (congrArg (fun i => (t i).app _ y)
          (e.symm_apply_apply j).symm) (hy.2 (e j))⟩⟩
  | h_empty =>
    exact ⟨U, 𝟙 U, fun j => j.elim, leftHornInclusions.rlp.id_mem U,
      isAffineMorphism_of_iso (.refl U), fun j => j.elim,
      fun x _ _ => ⟨x, ⟨rfl, fun j => j.elim⟩, fun y hy => hy.1⟩⟩
  | @h_option J _ h =>
    obtain ⟨Q, f, t, hf, hfa, ht, hQ⟩ := h (fun j => m (some j)) fun j => hm _
    have sq := IsPullback.of_hasPullback π (f ≫ m none)
    have hg : leftFibrations (Limits.pullback.snd π (f ≫ m none)) :=
      MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hπ
    have := hf.innerFibration
    have : Quasicategory Q := quasicategory_of_innerFibration f
    refine ⟨_, Limits.pullback.snd π (f ≫ m none) ≫ f, fun j => j.elim (Limits.pullback.fst _ _)
      fun j => Limits.pullback.snd _ _ ≫ t j, leftHornInclusions.rlp.comp_mem _ _ hg hf,
      (haff.of_isPullback_over hπ hb (by
        rw [Category.assoc, hm]
        exact leftHornInclusions.rlp.comp_mem _ _ hf hv) sq).comp hfa, ?_, fun {n} x p hp => ?_⟩
    · rintro (_ | j)
      · exact sq.w.trans (Category.assoc _ _ _).symm
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ht j)).trans
          (Category.assoc _ _ _).symm)
    · obtain ⟨z, ⟨hz, hzp⟩, hu⟩ := hQ x (fun j => p (some j)) fun j => hp _
      obtain ⟨w, hw₁, hw₂⟩ := exists_app_of_isPullback sq (p none) z
        ((hp none).trans (congrArg ((m none).app n) hz.symm))
      refine ⟨w, ⟨(congrArg (f.app n) hw₂).trans hz, ?_⟩, fun y hy => ?_⟩
      · rintro (_ | j)
        · exact hw₁
        · exact (congrArg ((t j).app n) hw₂).trans (hzp j)
      · exact Limits.Types.ext_of_isPullback (sq.map ((CategoryTheory.evaluation _ _).obj n))
          ((hy.2 none).trans hw₁.symm) ((hu _ ⟨hy.1, fun j => hy.2 (some j)⟩).trans hw₂.symm)

variable {M S K P B L : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  {hp : IsModuleFamily p}

/-- The unit sheaf on parameters without points is compact. -/
theorem hasCompactUnit_of_isEmpty [IsEmpty (L _⦋0⦌)] (w : L ⟶ S) : HasCompactUnit hp w := by
  intro e he
  have hC := hp.isStableCategory_sheaves w
  have hz : Limits.IsZero (hoObj e) :=
    (isZero_hoObj_sheaves_iff (hp := hp) w e).2 fun y => isEmptyElim y
  have : Quasicategory (underlyingQCat (sheaves hp.family w)).obj :=
    (underlyingQCat (sheaves hp.family w)).property
  let := hasZeroObject_hoFunctor hC.exists_zero
  let := hoPreadditive hC
  let := suspensionHasShift hC
  let := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  refine ⟨(isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hC
    (hp.isCocomplete_sheaves w) e).2 fun J Y _ f => ⟨∅, hz.eq_of_src _ _⟩, fun d => ?_⟩
  have : Subsingleton (hoObj e ⟶ hoObj d) := ⟨hz.eq_of_src⟩
  exact small_subsingleton _

/-- Over affine parameters the linked families contain a part that is affine or empty and holds
everything over the parameters at which all labels are linked that are linked somewhere. -/
theorem exists_linked_part {S K P B U W : SSet.{u + 1}} [Quasicategory S] {π : P ⟶ B}
    (hπ : leftFibrations π) (haff : IsAffineMorphism π) {b : B ⟶ S} (hb : leftFibrations b)
    {b' : P ⟶ S} (h : π ≫ b = b') {J : Type} [Finite J] {v : K ⟶ S} {Λ : J → J → Set (K _⦋0⦌)}
    (hΛ : ∀ (i j : J) {x y : K _⦋0⦌}, SSet.Edge x y → y ∈ Λ i j → x ∈ Λ i j)
    {g : U ⟶ linkedFamilies b v Λ} {a : W ⟶ linkedFamilies b' v Λ} {f : W ⟶ U}
    (hsq : IsPullback a f (linkedFamilies.map h v Λ) g)
    (hU : leftFibrations ((g ≫ linkedFamilies.proj b v Λ) ≫ v)) {c : U _⦋0⦌}
    (hc : IsStronglyInitial c) :
    ∃ (Z : SSet.{u + 1}) (i : Z ⟶ W), Mono i ∧
      (IsEmpty (Z _⦋0⦌) ∨ Quasicategory Z ∧ ∃ z : Z _⦋0⦌, IsStronglyInitial z) ∧
      ∀ (m : ℕ) (w : W _⦋m⦌), (∀ (i j : J), (∃ x, (g ≫ linkedFamilies.proj b v Λ).app _ x ∈ Λ i j) →
        (g ≫ linkedFamilies.proj b v Λ).app _ (f.app _ (W.map (SimplexCategory.const ⦋0⦌ ⦋m⦌
          (Fin.last m)).op w)) ∈ Λ i j) → w ∈ (Subcomplex.range i).obj (op ⦋m⦌) := by
  let κ : U ⟶ K := g ≫ linkedFamilies.proj b v Λ
  let m : J → (U ⟶ B) := fun j => g ≫ linkedFamilies.member b v Λ j
  have hm : ∀ j, m j ≫ b = κ ≫ v := fun j =>
    congrArg (g ≫ ·) (linkedFamilies.member_comp b v Λ j)
  have := hU.innerFibration
  have : Quasicategory U := quasicategory_of_innerFibration (κ ≫ v)
  -- the parameters at which all labels are linked that are linked somewhere
  let R : J → J → Prop := fun i j => ∃ x, κ.app (op ⦋0⦌) x ∈ Λ i j
  let Y : Set (U _⦋0⦌) := {y | ∀ i j, R i j → κ.app _ y ∈ Λ i j}
  have hY : ∀ {x y : U _⦋0⦌}, SSet.Edge x y → y ∈ Y → x ∈ Y := fun e h i j hij =>
    hΛ i j (e.map κ) (h i j hij)
  have hmem : ∀ {n : SimplexCategoryᵒᵖ} (x : U.obj n), (∀ e : ⦋0⦌ ⟶ n.unop, U.map e.op x ∈ Y) →
      ∀ i j, R i j → κ.app n x ∈ (InfinityCat.fullSubcomplex K (Λ i j)).obj n :=
    fun x hx i j hij e => by
      rw [← NatTrans.naturality_apply]
      exact hx e i j hij
  have hne : ∀ {n : SimplexCategoryᵒᵖ} (x : U.obj n) {i j : J},
      κ.app n x ∈ (InfinityCat.fullSubcomplex K (Λ i j)).obj n → R i j := fun {n} x i j hx =>
    ⟨U.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x, by
      rw [NatTrans.naturality_apply]
      exact hx _⟩
  have hout : ∀ {A : Type (u + 1)} (r : J → A), (∀ i j, R i j → r i = r j) → ∀ j,
      r (Quot.mk R j).out = r j := fun r hr j =>
    congrArg (Quot.lift r hr) (Quot.out_eq (Quot.mk R j))
  obtain ⟨Q, q, t, hq, hqa, ht, hQ⟩ := exists_affine_lifts hπ haff hb hU (Quot R)
    (fun i => m i.out) fun i => hm _
  -- the part of the families of lifts over these parameters
  let Z := InfinityCat.fullSubcomplex Q (q.app _ ⁻¹' Y)
  have hZ : ∀ {n : SimplexCategoryᵒᵖ} (z : (Z : SSet.{u + 1}).obj n) (e : ⦋0⦌ ⟶ n.unop),
      U.map e.op (q.app n z.1) ∈ Y := fun z e => by
    rw [← NatTrans.naturality_apply]
    exact z.2 e
  have htb : ∀ i, t i ≫ b' = (q ≫ κ) ≫ v := fun i => by
    rw [← h, reassoc_of% ht, hm]
    rfl
  let i₀ : (Z : SSet.{u + 1}) ⟶ linkedFamilies b' v Λ :=
    linkedFamilies.lift (Z.ι ≫ q ≫ κ) (fun j => Z.ι ≫ t (Quot.mk R j))
      (fun j => congrArg (Z.ι ≫ ·) (htb _))
      fun i j n z hz => by rw [Quot.sound (r := R) (hne _ hz)]
  have hi₀ : i₀ ≫ linkedFamilies.map h v Λ = (Z.ι ≫ q) ≫ g := by
    refine linkedFamilies.hom_ext rfl fun j => NatTrans.ext (funext fun n =>
      ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ht (Quot.mk R j)) n) z.1).trans
      (hout (fun j => (m j).app n (q.app n z.1)) (fun i j hij => linkedFamilies.member_app_eq
        (g.app _ _) (hmem _ (hZ z) i j hij)) j)
  let i : (Z : SSet.{u + 1}) ⟶ W := hsq.lift i₀ (Z.ι ≫ q) hi₀
  have hif : i ≫ f = Z.ι ≫ q := hsq.lift_snd _ _ _
  have hia : i ≫ a = i₀ := hsq.lift_fst _ _ _
  have hπt : ∀ {n : SimplexCategoryᵒᵖ} (z : Q.obj n) (α : Quot R),
      π.app n ((t α).app n z) = (m α.out).app n (q.app n z) := fun z α =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (ht α) _) z
  refine ⟨Z, i, ?_, ?_, fun n w hw => ?_⟩
  · have : ∀ n, Mono (i.app n) := fun n => (mono_iff_injective _).2 fun z z' hz => by
      have h₁ := (ConcreteCategory.congr_hom (NatTrans.congr_app hif n) z).symm.trans
        ((congrArg (f.app n) hz).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hif n) z'))
      have h₂ := (ConcreteCategory.congr_hom (NatTrans.congr_app hia n) z).symm.trans
        ((congrArg (a.app n) hz).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hia n) z'))
      refine Subtype.ext ((hQ _ _ (hπt z.1)).unique ⟨rfl, fun _ => rfl⟩ ⟨h₁.symm, fun α => ?_⟩)
      obtain ⟨j, rfl⟩ := Quot.exists_rep α
      exact congrArg ((linkedFamilies.member b' v Λ j).app n) h₂.symm
    exact NatTrans.mono_of_mono_app _
  · obtain ⟨q₀, hq₀⟩ := (exists_isStronglyInitial_iff_of_iso
      (asIso (Limits.pullback.snd (𝟙 U) q))).1 (hqa.exists_isStronglyInitial_pullback
        (leftHornInclusions.rlp.id_mem U) hc)
    by_cases hqY : q.app _ q₀ ∈ Y
    · have := hq.innerFibration
      have : Quasicategory Q := quasicategory_of_innerFibration q
      exact Or.inr ⟨quasicategory_fullSubcomplex _, ⟨q₀, (vertex_mem_fullSubcomplex_iff _).2 hqY⟩,
        isStronglyInitial_of_val hq₀⟩
    · refine Or.inl ⟨fun z => hqY ?_⟩
      obtain ⟨e⟩ := hq₀.nonempty_edge z.1
      exact hY (e.map q) ((vertex_mem_fullSubcomplex_iff (P := q.app _ ⁻¹' Y) z.1).1 z.2)
  · let x := f.app _ w
    have hx : ∀ e : ⦋0⦌ ⟶ ⦋n⦌, U.map e.op x ∈ Y := mem_of_lastVertex_mem hY x (by
      rw [← NatTrans.naturality_apply]
      exact hw)
    have hwg := ConcreteCategory.congr_hom (NatTrans.congr_app hsq.w (op ⦋n⦌)) w
    have hκ : (linkedFamilies.proj b' v Λ).app _ (a.app _ w) = κ.app _ x :=
      congrArg ((linkedFamilies.proj b v Λ).app _) hwg
    obtain ⟨z, ⟨hz, hzt⟩, -⟩ := hQ x
      (fun α => (linkedFamilies.member b' v Λ α.out).app _ (a.app _ w))
      fun α => congrArg ((linkedFamilies.member b v Λ α.out).app _) hwg
    let z' : (Z : SSet.{u + 1}) _⦋n⦌ := ⟨z, fun e => by
      rw [Set.mem_preimage, NatTrans.naturality_apply, hz]
      exact hx e⟩
    refine ⟨z', Limits.Types.ext_of_isPullback
      (hsq.map ((CategoryTheory.evaluation _ _).obj (op ⦋n⦌))) ?_ ?_⟩
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hia _) z').trans
        (Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun j => ?_))))
      · exact (congrArg (κ.app _) hz).trans hκ.symm
      · refine (hzt _).trans (hout
          (fun j => (linkedFamilies.member b' v Λ j).app _ (a.app _ w)) (fun i j hij => ?_) j)
        exact linkedFamilies.member_app_eq _ (hκ.symm ▸ hmem x hx i j hij)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hif _) z').trans hz

/-- **Linked families of an affine map have compact units** over those of its base. -/
theorem hasCompactUnits_linkedFamilies_map (hgen : UnitGenerates hp)
    (hS : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    {π : P ⟶ B} (hπ : leftFibrations π) (haff : IsAffineMorphism π) {b : B ⟶ S}
    (hb : leftFibrations b) {b' : P ⟶ S} (h : π ≫ b = b') {J : Type} [Finite J] {v : K ⟶ S}
    (hv : leftFibrations v) {Λ : J → J → Set (K _⦋0⦌)}
    (hΛ : ∀ (i j : J) {x y : K _⦋0⦌}, SSet.Edge x y → y ∈ Λ i j → x ∈ Λ i j)
    (hcut : ∀ i j, IsLocallyCutOut p v (Λ i j)) :
    HasCompactUnits hp (linkedFamilies.proj b v Λ ≫ v) (linkedFamilies.map h v Λ) := by
  intro U W g a f hsq hg c hc
  obtain ⟨n, hn⟩ : ∃ n, (Set.ofPred fun e : J × J =>
      (∃ x, (g ≫ linkedFamilies.proj b v Λ).app _ x ∈ Λ e.1 e.2) ∧
        ∃ x, (g ≫ linkedFamilies.proj b v Λ).app _ x ∉ Λ e.1 e.2).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing U W with
  | _ n ih =>
    subst hn
    let κ : U ⟶ K := g ≫ linkedFamilies.proj b v Λ
    have hκ : leftFibrations κ :=
      leftHornInclusions.rlp.comp_mem _ _ hg (leftFibrations_linkedFamilies b v Λ hb hΛ)
    have hκv : leftFibrations (κ ≫ v) := leftHornInclusions.rlp.comp_mem _ _ hκ hv
    obtain ⟨Z, i, _, hZ, hi⟩ := exists_linked_part hπ haff hb h hΛ hsq hκv hc
    refine HasCompactUnit.of_isCutOut (v := κ ≫ v) hS hκv hc
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hsq
        (leftFibrations_linkedFamilies_map h v hπ hΛ))
      (E := {e : J × J // (∃ x, κ.app _ x ∈ Λ e.1 e.2) ∧ ∃ x, κ.app _ x ∉ Λ e.1 e.2})
      (fun e => hcut e.1.1 e.1.2 κ hκ c hc) (fun e V r hr ⟨x, hx⟩ hrx => ⟨_, _, _,
        IsPullback.of_hasPullback f r, ?_⟩) i ?_ fun m w hw => hi m w fun i j hij => ?_
    · exact ih _ (Set.ncard_lt_ncard
        ⟨fun e he => ⟨he.1.imp' _ fun _ h => h, he.2.imp' _ fun _ h => h⟩,
          fun h => (h (a := e.1) e.2).1.elim hrx⟩) (r ≫ g) _ _
          ((IsPullback.of_hasPullback f r).flip.paste_vert hsq.flip).flip
          (leftHornInclusions.rlp.comp_mem _ _ hr hg) x hx rfl
    · obtain _ | ⟨_, z, hz⟩ := hZ
      · exact hasCompactUnit_of_isEmpty _
      · exact hasCompactUnit_of_isStronglyInitial hgen _ hz
    · by_contra h'
      exact h' (hw ⟨(i, j), hij, _, h'⟩)

end SatakeTheory
