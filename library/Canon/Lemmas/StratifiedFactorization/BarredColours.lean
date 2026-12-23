/-
The colours of the operads of disks and of the ordinary operads over a `B`-manifold.
-/
import Canon.Lemmas.StratifiedFactorization.NestedFamilies

/-!
# The colours of the ordinary operad over a `B`-manifold, and disks over it

Where a family has one mark, lifting its members to `E` is choosing an object of `E`.  So the
colours of the barred `Mfld(B)_{/X}`, which is built from the ordinary category of `B`-manifolds,
are the objects of the slice of that category over `X`.  The colours of the operads of disks are
those whose manifold is a disk.

## Main definitions and results

* `BManifold.soleMember_bijective`: families with one mark are objects of `E`.
* `BManifold.barUnderlyingIso B`: the barred families of one member form the ordinary category of
  `B`-manifolds.
* `BManifold.barColour X`: the underlying category of the barred `Mfld(B)_{/X}` is the slice of that
  category over `X`, and `BManifold.barColour_comp` says that it has the same map to `B`-manifolds.
* `BManifold.underlyingFullIso`: the underlying category of a full part is a full part.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Topology InfinityCat
open Topology.SnglrFam

noncomputable section

namespace BManifold

/-! ### Simplices of a pullback -/

section Pullback

variable {P Q R : SSet.{1}} (f : P ⟶ R) (g : Q ⟶ R) {n : SimplexCategoryᵒᵖ}

theorem pullback_ext {a b : (Limits.pullback f g).obj n}
    (h₁ : (Limits.pullback.fst f g).app n a = (Limits.pullback.fst f g).app n b)
    (h₂ : (Limits.pullback.snd f g).app n a = (Limits.pullback.snd f g).app n b) : a = b :=
  Limits.Types.ext_of_isPullback
    ((IsPullback.of_hasPullback f g).map ((CategoryTheory.evaluation _ (Type 1)).obj n)) h₁ h₂

theorem exists_pullback (a : P.obj n) (b : Q.obj n) (h : f.app n a = g.app n b) :
    ∃ c : (Limits.pullback f g).obj n,
      (Limits.pullback.fst f g).app n c = a ∧ (Limits.pullback.snd f g).app n c = b :=
  Limits.Types.exists_of_isPullback
    ((IsPullback.of_hasPullback f g).map ((CategoryTheory.evaluation _ (Type 1)).obj n)) a b h

theorem fst_snd_eq (c : (Limits.pullback f g).obj n) :
    f.app n ((Limits.pullback.fst f g).app n c) = g.app n ((Limits.pullback.snd f g).app n c) :=
  ConcreteCategory.congr_hom (congr_app (Limits.pullback.condition (f := f) (g := g)) n) c

end Pullback

/-! ### Families with one mark -/

section OneMark

variable {O M C E : SSet.{1}} {π : M ⟶ O} {mem : M ⟶ C} {f : E ⟶ C} {A : O.Subcomplex}
  {d k : SimplexCategoryᵒᵖ}

theorem Members.lift_eq_lift (x : Members π mem f d) {θ θ' : d ⟶ k} (hθ : θ = θ') {m m' : M.obj k}
    (hm : m = m') (h : π.app k m = O.map θ x.base) (h' : π.app k m' = O.map θ' x.base) :
    x.lift θ m h = x.lift θ' m' h' := by
  subst hθ hm
  rfl

variable (mem f) (a : (A : SSet.{1}) ⟶ M) (ha : a ≫ π = A.ι)

include ha in
theorem mark_eq (b : (A : SSet.{1}).obj d) : π.app d (a.app d b) = b.1 :=
  ConcreteCategory.congr_hom (congr_app ha d) b

/-- The member at the only mark. -/
def soleMember : (A.preimage (alongMembers.toBase π mem f) : SSet.{1}) ⟶ E where
  app d := TypeCat.ofHom fun x => x.1.lift (𝟙 d) (a.app d ⟨x.1.base, x.2⟩)
    ((mark_eq a ha _).trans x.1.map_id_base.symm)
  naturality d k θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    let b : (A : SSet.{1}).obj d := ⟨x.1.base, x.2⟩
    have h : π.app k (M.map θ (a.app d b)) = O.map (𝟙 d ≫ θ) x.1.base := by
      rw [Category.id_comp, NatTrans.naturality_apply, mark_eq a ha]
    exact (x.1.lift_eq_lift ((Category.comp_id θ).trans (Category.id_comp θ).symm)
      (NatTrans.naturality_apply a θ b) _ h).trans (x.1.natural (𝟙 d) θ (a.app d b) _ h)

theorem soleMember_comp : soleMember mem f a ha ≫ f =
    A.fromPreimage (alongMembers.toBase π mem f) ≫ a ≫ mem :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => x.1.over (𝟙 d) _ _

variable (hu : ∀ d (m : M.obj d) (h : π.app d m ∈ A.obj d), a.app d ⟨_, h⟩ = m)

include hu in
theorem eq_map_mark (b : (A : SSet.{1}).obj d) (θ : d ⟶ k) {m : M.obj k}
    (h : π.app k m = O.map θ b.1) : m = M.map θ (a.app d b) := by
  rw [← hu k m (h ▸ A.map θ b.2), ← NatTrans.naturality_apply]
  exact congrArg (a.app k) (Subtype.ext h)

include hu in
theorem lift_eq_map_soleMember
    (x : (A.preimage (alongMembers.toBase π mem f) : SSet.{1}).obj d) (θ : d ⟶ k) (m : M.obj k)
    (h : π.app k m = O.map θ x.1.base) :
    x.1.lift θ m h = E.map θ ((soleMember mem f a ha).app d x) := by
  have hm := eq_map_mark a hu ⟨x.1.base, x.2⟩ θ h
  have h' : π.app k (M.map θ (a.app d ⟨x.1.base, x.2⟩)) = O.map (𝟙 d ≫ θ) x.1.base := by
    rw [← hm, h, Category.id_comp]
  exact (x.1.lift_eq_lift (Category.id_comp θ).symm hm h h').trans
    (x.1.natural (𝟙 d) θ (a.app d ⟨x.1.base, x.2⟩) _ h')

include hu in
/-- If the marked members are all of `C`, then a family with one mark is an object of `E`. -/
theorem soleMember_bijective (hmem : ∀ d, Function.Bijective ((a ≫ mem).app d)) (d) :
    Function.Bijective ((soleMember mem f a ha).app d) := by
  refine ⟨fun x y h => Subtype.ext (Members.ext' ?_ fun k θ m e e' => ?_), fun e => ?_⟩
  · have hf (z) := ConcreteCategory.congr_hom (congr_app (soleMember_comp mem f a ha) d) z
    exact congrArg Subtype.val
      ((hmem d).1 ((hf x).symm.trans ((congrArg (f.app d) h).trans (hf y))))
  · rw [lift_eq_map_soleMember mem f a ha hu x, lift_eq_map_soleMember mem f a ha hu y, h]
  · obtain ⟨b, hb⟩ := (hmem d).2 (f.app d e)
    refine ⟨⟨⟨b.1, fun k θ _ _ => E.map θ e, fun k l θ η _ _ _ => Functor.map_comp_apply E θ η e,
      fun k θ m h => ?_⟩, b.2⟩, Functor.map_id_apply E _ e⟩
    refine (NatTrans.naturality_apply f θ e).trans ((congrArg (C.map θ) hb.symm).trans ?_)
    exact (NatTrans.naturality_apply mem θ (a.app d b)).symm.trans
      (congrArg (mem.app k) (eq_map_mark a hu b θ h).symm)

end OneMark

/-! ### The ordinary nerve of one-member families -/

section Chain

variable {d : SimplexCategoryᵒᵖ}

/-- The marked chain of a chain of one-member families. -/
def markChain (s : (nerve SnglrFam : SSet.{1}).obj d)
    (h : IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app d s)) :
    (nerve SnglrFamPt : SSet.{1}).obj d :=
  { obj := fun i => ⟨s.obj i, Fin.cast (h.card ⟨i⟩).symm 0⟩
    map := fun {i j} f => ⟨s.map f, by
      have hij : (ULift.up i : ULift.{0} (Fin (d.unop.len + 1))) ≤ ULift.up j :=
        ULift.up_le.2 (leOfHom f)
      let v := CoherentNerve.Chains.edge _ _ hij (op ⦋0⦌)
      exact (congrArg (fun w => HomSimplex.index w _) (CoherentNerve.constMap_app
        (CoherentNerve.down _ ⋙ s) ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ hij (op ⦋0⦌) v).symm).trans (h.index _ _ _ v _)⟩
    map_id := fun i => Subtype.ext (s.map_id i)
    map_comp := fun f g => Subtype.ext (s.map_comp f g) }

theorem forget_markChain (s : (nerve SnglrFam : SSet.{1}).obj d)
    (h : IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app d s)) :
    (nerveMap (CoherentNerve.underlying SnglrFamPt.forget)).app d (markChain s h) = s := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (CoherentNerve.underlying_map SnglrFamPt.forget _).trans
    ((homEquiv' _ _).symm_apply_eq.2 rfl)

/-- It is the only marked chain over it. -/
theorem markChain_eq {s : (nerve SnglrFam : SSet.{1}).obj d}
    (h : IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app d s))
    {G : (nerve SnglrFamPt : SSet.{1}).obj d}
    (hG : (nerveMap (CoherentNerve.underlying SnglrFamPt.forget)).app d G = s) :
    markChain s h = G := by
  refine CoherentNerve.ofNerve_app_injective SnglrFamPt d ?_
  obtain ⟨i, hi, -⟩ := existsUnique_markAt h _ ((forget_ofNerve (markChain s h)).trans
    (congrArg _ (forget_markChain s h)))
  obtain ⟨j, hj, -⟩ := existsUnique_markAt h _ ((forget_ofNerve G).trans (congrArg _ hG))
  rw [← hi, ← hj, Subsingleton.elim i j]

end Chain

/-! ### The ordinary category -/

section Bar

variable (B : CategoryOfBasics) {d : SimplexCategoryᵒᵖ}

/-- The chain of families of singular manifolds of a barred simplex. -/
abbrev barChain : mfldTensorBar B ⟶ nerve SnglrFam :=
  Limits.pullback.fst _ _

/-- The families of a barred simplex over `⟨1⟩` have one member. -/
theorem isOverPt_bar (x : (underlying (mfldTensorBar.proj B) : SSet.{1}).obj d) :
    IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app d ((barChain B).app d x.1)) := by
  exact fst_snd_eq (CoherentNerve.ofNerve SnglrFam)
    (alongMembers.toBase _ _ _ : mfldTensor B ⊤ ⟶ snglrTensorNerve) x.1 ▸ isOverPt_of_mem x.2

/-- The marked chain of a barred family of one member. -/
def barMarkChain : (underlying (mfldTensorBar.proj B) : SSet.{1}) ⟶ nerve SnglrFamPt where
  app _ := TypeCat.ofHom fun x => markChain _ (isOverPt_bar B x)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    markChain_eq (isOverPt_bar B ((underlying (mfldTensorBar.proj B)).toSSet.map θ x))
      ((NatTrans.naturality_apply (nerveMap _) θ _).trans
        ((congrArg _ (forget_markChain _ (isOverPt_bar B x))).trans
          (NatTrans.naturality_apply (barChain B) θ x.1).symm))

/-- The mark of a barred family of one member. -/
def barMark : (underlying (mfldTensorBar.proj B) : SSet.{1}) ⟶ mfldTensorBarMarked B :=
  Limits.pullback.lift (Subcomplex.ι _) (barMarkChain B)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
      (forget_markChain _ (isOverPt_bar B x)).symm)

theorem barMark_fst : barMark B ≫ Limits.pullback.fst _ _ = Subcomplex.ι _ :=
  Limits.pullback.lift_fst _ _ _

theorem barMark_snd : barMark B ≫ Limits.pullback.snd _ _ = barMarkChain B :=
  Limits.pullback.lift_snd _ _ _

/-- It is the only one. -/
theorem barMark_eq (m : (mfldTensorBarMarked B).obj d)
    (h : (Limits.pullback.fst _ _ : mfldTensorBarMarked B ⟶ mfldTensorBar B).app d m ∈
      (underlying (mfldTensorBar.proj B)).obj d) : (barMark B).app d ⟨_, h⟩ = m := by
  refine pullback_ext _ _ (ConcreteCategory.congr_hom (congr_app (barMark_fst B) d) _) ?_
  exact (ConcreteCategory.congr_hom (congr_app (barMark_snd B) d) _).trans
    (markChain_eq (isOverPt_bar B ⟨_, h⟩) (fst_snd_eq (barChain B) _ m).symm)

/-- Its manifold is the member of the family of `B`-manifolds. -/
theorem snd_member_barMark (x : (underlying (mfldTensorBar.proj B) : SSet.{1}).obj d) :
    (Limits.pullback.snd _ _ : category B ⟶ mfld B).app d
        ((barMark B ≫ mfldTensorBarMarked.member B).app d x) =
      ((theMember (forgetOn B ⊤)).app d ⟨(mfldTensorBar.toMfld B).app d x.1, x.2⟩).1 := by
  have hm : mfldTensorBarMarked.member B ≫ Limits.pullback.snd _ _ =
    mfldTensorBarMarked.toMarked B ≫ mfldTensorMarked.member B := Limits.pullback.lift_snd _ _ _
  refine (ConcreteCategory.congr_hom (congr_app hm d) ((barMark B).app d x)).trans
    (congrArg Subtype.val ?_)
  have hx : IsOverPt 1 ((mfldTensorBar.toMfld B).app d x.1).base := isOverPt_of_mem x.2
  have hz := congrArg ((mfldTensorBar.toMfld B).app d)
    (ConcreteCategory.congr_hom (congr_app (barMark_fst B) d) x)
  obtain ⟨i, hi, -⟩ := existsUnique_markAt hx _
    ((mfldTensorBarMarked.toMarked_mem ((barMark B).app d x)).trans (congrArg Members.base hz))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact lift_eq_of_eq hz hi.symm _ _

/-- A barred simplex is given by its simplex of families of `B`-manifolds. -/
theorem toMfld_injective : Function.Injective ((mfldTensorBar.toMfld B).app d) := fun x y h =>
  pullback_ext _ _ (CoherentNerve.ofNerve_app_injective SnglrFam d
    ((fst_snd_eq _ _ x).trans ((congrArg Members.base h).trans (fst_snd_eq _ _ y).symm))) h

/-- A simplex of the ordinary category is given by its simplex of `B`-manifolds. -/
theorem category_snd_injective : Function.Injective
    ((Limits.pullback.snd _ _ : category B ⟶ mfld B).app d) := fun x y h =>
  pullback_ext _ _ (CoherentNerve.ofNerve_app_injective SnglrInfty d
    ((fst_snd_eq _ _ x).trans ((congrArg ((forget B).app d) h).trans (fst_snd_eq _ _ y).symm))) h

/-- Barred families of one member are objects of the ordinary category of `B`-manifolds. -/
theorem barMark_member_bijective (d) :
    Function.Bijective ((barMark B ≫ mfldTensorBarMarked.member B).app d) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · have h' := (snd_member_barMark B x).symm.trans ((congrArg ((Limits.pullback.snd _ _ :
      category B ⟶ mfld B).app d) h).trans (snd_member_barMark B y))
    exact Subtype.ext (toMfld_injective B
      (congrArg Subtype.val (theMember_injective (forgetOn B ⊤) d (Subtype.ext h'))))
  · obtain ⟨x', hx'⟩ := exists_theMember_eq (forgetOn B ⊤) (d := d)
      ⟨(Limits.pullback.snd _ _ : category B ⟶ mfld B).app d z, fun _ => trivial⟩
    have hb : x'.1.base = singleApp ((CoherentNerve.ofNerve SnglrInfty).app d
        ((Limits.pullback.fst _ _ : category B ⟶ nerve SnglrInfty).app d z)) := by
      refine (singleApp_member_markAt _ (isOverPt_base _ x'.2)).symm.trans (congrArg singleApp ?_)
      refine (theMember_comp _ x').symm.trans ((congrArg ((forgetOn B ⊤).app d) hx').trans ?_)
      exact (fst_snd_eq _ _ z).symm
    obtain ⟨x, -, hx⟩ := exists_pullback (CoherentNerve.ofNerve SnglrFam)
      (alongMembers.toBase _ _ _ : mfldTensor B ⊤ ⟶ snglrTensorNerve)
      ((nerveMap (CoherentNerve.underlying singleFunctor)).app d _) x'.1
      ((CoherentNerve.ofOrderFunctor_comp_enriched singleFunctor _).symm.trans hb.symm)
    have hx₁ : x ∈ (underlying (mfldTensorBar.proj B)).obj d :=
      (congrArg (· ∈ (underlying (mfldTensor.proj B ⊤)).obj d) hx).mpr x'.2
    refine ⟨⟨x, hx₁⟩, category_snd_injective B ((snd_member_barMark B _).trans ?_)⟩
    exact (congrArg (fun y => ((theMember (forgetOn B ⊤)).app d y).1) (Subtype.ext hx)).trans
      (congrArg Subtype.val hx')

/-- The underlying category of the barred families is the ordinary category of `B`-manifolds. -/
def barUnderlyingIso : (underlying (mfldTensorBar.proj B) : SSet.{1}) ≅ category B :=
  have : IsIso (barMark B ≫ mfldTensorBarMarked.member B) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2
      (barMark_member_bijective B d)
  asIso (barMark B ≫ mfldTensorBarMarked.member B)

variable {B} (X : (category B) _⦋0⦌)

/-- The object of a colour of the barred `Mfld(B)_{/X}`. -/
def barColour : (underlying (MfldBarOver.proj X) : SSet.{1}) ⟶
    altSliceOver (Y := Δ[0]) (W := category B) (SSet.const X) :=
  soleMember (mfldTensorBarMarked.member B) (altSliceOver.forget _) (barMark B) (barMark_fst B)

theorem barColour_comp : barColour X ≫ altSliceOver.forget _ =
    Subcomplex.fromPreimage (underlying (mfldTensorBar.proj B)) (MfldBarOver.toMfldBar X) ≫
      (barUnderlyingIso B).hom :=
  soleMember_comp (mfldTensorBarMarked.member B)
    (altSliceOver.forget (Y := Δ[0]) (W := category B) (SSet.const X)) (barMark B) (barMark_fst B)

instance isIso_barColour : IsIso (barColour X) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2
    (soleMember_bijective _ _ _ _ (fun _ => barMark_eq B) (barMark_member_bijective B) d)

end Bar

/-! ### The disks -/

section Full

variable {K L : SSet.{1}} {S : Set (K _⦋0⦌)} {T : Set (L _⦋0⦌)} {p : K ⟶ NFin.{1}}
  (e : (underlying p : SSet.{1}) ⟶ L)
  (h : ∀ v : (underlying p : SSet.{1}) _⦋0⦌, v.1 ∈ S ↔ e.app _ v ∈ T)

include h in
theorem mem_full_iff {d : SimplexCategoryᵒᵖ} (x : (underlying p : SSet.{1}).obj d) :
    x.1 ∈ (fullSubcomplex K S).obj d ↔ e.app d x ∈ (fullSubcomplex L T).obj d :=
  forall_congr' fun v => (h ((underlying p).toSSet.map v.op x)).trans
    (congrArg (· ∈ T) (NatTrans.naturality_apply e v.op x)).to_iff

/-- The map from the underlying category of a full part to that of the whole. -/
def underlyingFull : (underlying ((fullSubcomplex K S).ι ≫ p) : SSet.{1}) ⟶
    (fullSubcomplex L T : SSet.{1}) :=
  Subcomplex.lift ((underlying p).fromPreimage (fullSubcomplex K S).ι ≫ e) (by
    rintro d _ ⟨x, rfl⟩
    exact (mem_full_iff e h ⟨x.1.1, x.2⟩).1 x.1.2)

/-- The underlying category of a full part is a full part of the underlying category. -/
def underlyingFullIso [IsIso e] : (underlying ((fullSubcomplex K S).ι ≫ p) : SSet.{1}) ≅
    (fullSubcomplex L T : SSet.{1}) :=
  have : IsIso (underlyingFull e h) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2 (by
      have he := (isIso_iff_bijective _).1 ((NatTrans.isIso_iff_isIso_app e).1 inferInstance d)
      refine ⟨fun x y hxy => ?_, fun y => ?_⟩
      · exact Subtype.ext (Subtype.ext (Subtype.mk.inj (he.1 (congrArg Subtype.val hxy))))
      · obtain ⟨x, hx⟩ := he.2 y.1
        exact ⟨⟨⟨x.1, (mem_full_iff e h x).2 (hx ▸ y.2)⟩, x.2⟩, Subtype.ext hx⟩)
  asIso (underlyingFull e h)

end Full

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- A family of one member is one of disks if its member is a disk. -/
theorem mem_diskFamilies_iff_theMember (x : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    x.1 ∈ diskFamilies B P ↔ ((theMember (forgetOn B P)).app _ x).1 ∈ IsDisk B := by
  refine ⟨fun h => h _ _, fun h m hm => ?_⟩
  obtain ⟨i, hi, -⟩ := existsUnique_markAt (isOverPt_of_mem x.2) m
    (hm.trans x.1.map_id_base)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (congrArg (fun y : (mfldOn B P) _⦋0⦌ => y.1 ∈ IsDisk B)
    (lift_eq_of_eq (f := forgetOn B P) rfl hi (hi ▸ hm) hm)).mp h

/-- A colour of `Mfld(B)_{/X}` is one of `Disk(B)_{/X}` if its manifold is a disk. -/
theorem mem_diskFamilies_iff_colour (X : BManifold B)
    (v : (underlying (MfldOver.proj X) : SSet.{1}) _⦋0⦌) :
    v.1 ∈ (MfldOver.toMfld X).app _ ⁻¹' diskFamilies B ⊤ ↔ (colourIso X).hom.app _ v ∈
      (altSliceOver.forget (Y := Δ[0]) (W := mfld B) (SSet.const X)).app _ ⁻¹' IsDisk B :=
  (mem_diskFamilies_iff_theMember (B := B) (P := ⊤) ⟨(MfldOver.toMfld X).app _ v.1, v.2⟩).trans
    (congrArg (fun z : (mfldOn B ⊤) _⦋0⦌ => z.1 ∈ IsDisk B) (colourIso_apply X v).symm).to_iff

/-- A colour of the barred `Mfld(B)_{/X}` is one of disks if its manifold is a disk. -/
theorem mem_diskBar_iff_colour (X : (category B) _⦋0⦌)
    (v : (underlying (MfldBarOver.proj X) : SSet.{1}) _⦋0⦌) :
    v.1 ∈ (MfldBarOver.toMfldBar X).app _ ⁻¹' (DiskBar B).obj (op ⦋0⦌) ↔ (barColour X).app _ v ∈
      (altSliceOver.forget (Y := Δ[0]) (W := category B) (SSet.const X) ≫
        Limits.pullback.snd _ _).app _ ⁻¹' IsDisk B := by
  let w : (underlying (mfldTensorBar.proj B) : SSet.{1}) _⦋0⦌ :=
    ⟨(MfldBarOver.toMfldBar X).app _ v.1, v.2⟩
  have h : (altSliceOver.forget _).app _ ((barColour X).app _ v) =
      (barMark B ≫ mfldTensorBarMarked.member B).app _ w := v.1.over (𝟙 _) _ _
  refine (vertex_mem_fullSubcomplex_iff _).trans ?_
  refine (mem_diskFamilies_iff_theMember (B := B) (P := ⊤)
    ⟨(mfldTensorBar.toMfld B).app _ w.1, w.2⟩).trans ?_
  exact (congrArg (· ∈ IsDisk B) ((snd_member_barMark B w).symm.trans
    (congrArg ((Limits.pullback.snd _ _ : category B ⟶ mfld B).app _) h.symm))).to_iff

end BManifold
