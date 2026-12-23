import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechImage
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.Replacement.Pullback
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.SatakeTheory.Existence.Proofs.LevelParts

/-!
# Sections that descend because they are invariant

Let `f : U ⟶ K` be a left fibration that is surjective on vertices and `Q` a class of coCartesian
sections over `U` such that the two pullbacks of each member to `U ×_K U` are equivalent and
pullback from `U` to the fibre powers is fully faithful on `Q`.  Then restriction along `f` is an
equivalence between the sections over `K` whose restriction lies in `Q` and the members of `Q`: no
cocycle has to be chosen.

## Main results

* `SatakeTheory.descends_desc_fibreTuples`: descent along the replacement of the Čech nerve.
* `SatakeTheory.isEquivalenceBetween_restriction_of_invariant`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (sectionsOver restriction familyOver Descends)
open InfinityCat.MappingFamily (family toBase toFamily)
open DerivedGeometry

noncomputable section

namespace SatakeTheory

variable {U K X S : SSet.{u}} {q : X ⟶ S}

section Descent

variable [Quasicategory S]

/-- The levels of the Čech nerve. -/
abbrev cechLevel : AsSmall.{u} SimplexCategory ⥤ SimplexCategory := AsSmall.down

/-- Sections descend along the replacement of the fibre powers of a map with a section. -/
theorem descends_desc_fibreTuples_of_section {f : U ⟶ K} (σ : K ⟶ U) (hσ : σ ≫ f = 𝟙 K)
    (hq : InnerFibration q) (v : K ⟶ S) :
    Descends q v (replacement.desc (fibreTuplesImage f cechLevel)) := by
  let D : AsSmall.{u} SimplexCategory ⥤ AsSmall.{u} SimplexCategory :=
    AsSmall.down ⋙ shiftSimplex ⋙ AsSmall.up
  refine replacement.descends_of_shift (P := fibreTuples f cechLevel) hq v
    (fibreTuplesImage f cechLevel) D
    { app := fun i => AsSmall.up.map (shiftSimplexSucc.app (AsSmall.down.obj i))
      naturality := fun i j φ => ULift.ext _ _
        (shiftSimplexSucc.naturality (AsSmall.down.map φ)) }
    (j₀ := AsSmall.up.obj ⦋0⦌)
    { app := fun i => AsSmall.up.map (shiftSimplexZero.app (AsSmall.down.obj i))
      naturality := fun i j φ => ULift.ext _ _
        (shiftSimplexZero.naturality (AsSmall.down.map φ)) }
    { app := fun i => prependSection σ hσ (AsSmall.down.obj i.unop)
      naturality := fun i j φ => ?_ } (sectionTuple σ hσ) ?_ ?_ ?_ ?_
  · ext n p
    apply Subtype.ext
    refine Prod.ext rfl (funext fun a => ?_)
    induction a using Fin.cases <;> rfl
  · ext n z
    rfl
  · intro i
    ext n p
    exact Subtype.ext (Prod.ext rfl (funext fun a => rfl))
  · intro i
    ext n p
    exact Subtype.ext (Prod.ext rfl (funext fun a => rfl))
  · intro i
    ext n p
    rfl

/-- **CoCartesian sections descend along the replacement of the fibre powers** of a left fibration
that is surjective on vertices: locally it has a section. -/
theorem descends_desc_fibreTuples [Quasicategory K] {f : U ⟶ K} (hf : leftFibrations f)
    (hsurj : ∀ z : K _⦋0⦌, ∃ u, f.app _ u = z) (hq : IsCoCartesianFibration q) (v : K ⟶ S) :
    Descends q v (replacement.desc (fibreTuplesImage f cechLevel)) := by
  refine MarkedPair.descends_of_forall_slice hq _ fun z => ?_
  obtain ⟨u, hu⟩ := hsurj z
  let g := altSlice.forget (SSet.const z : Δ[0] ⟶ K)
  obtain ⟨σ, hσ⟩ := exists_lift_of_isStronglyInitial hf g (HomInitial.isStronglyInitial_identity z)
    u (hu.trans (SSet.yonedaEquiv_const z).symm)
  obtain ⟨s, hs⟩ := exists_section_toBase f g σ hσ
  exact replacement.descends_toBase g hq.1 _ (P := fibreTuples f cechLevel)
    (P' := fibreTuples (toBase f g) cechLevel) (ε' := fibreTuplesImage (toBase f g) cechLevel)
    { app := fun i => fibrePowerBaseChange f g (cechLevel.obj i.unop)
      naturality := fun _ _ _ => rfl }
    (fun i => rfl) (fun i n x y => fibrePowerBaseChange_injective f g _ n x y)
    (fun i n x z => exists_fibrePowerBaseChange_eq f g _ n x z)
    (descends_desc_fibreTuples_of_section s hs hq.1 _)

/-- Sections descend along the replacement of a constant diagram on simplices. -/
theorem descends_desc_const (hq : InnerFibration q) (v : K ⟶ S) :
    Descends q v (replacement.desc (𝟙 ((Functor.const (AsSmall.{u} SimplexCategory)ᵒᵖ).obj K))) :=
  replacement.descends_of_shift hq v _
    ((Functor.const _).obj (AsSmall.up.obj ⦋0⦌))
    { app := fun i => AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj i))
      naturality := fun _ _ _ =>
        ULift.ext _ _ (SimplexCategory.isTerminalZero.hom_ext _ _) } (𝟙 _)
    { app := fun _ => 𝟙 K, naturality := fun _ _ _ => rfl } (𝟙 K) rfl (fun _ => rfl)
    (fun _ => rfl) fun _ => rfl

end Descent

/-- If `R ≫ D` is the identity and `R` is fully faithful on a class `Q`, then `D` is an equivalence
between the objects equivalent to images of members of `Q` and `Q`. -/
theorem isEquivalenceBetween_of_retract {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    {R : A ⟶ B} {D : B ⟶ A} (h : R ≫ D = 𝟙 A) {Q : Set (A _⦋0⦌)}
    (hQ : ∀ {x y : A _⦋0⦌} (e : Edge x y), IsInvertibleEdge e → x ∈ Q → y ∈ Q)
    (hR : InfinityCat.IsFullyFaithful ((InfinityCat.fullSubcomplex A Q).ι ≫ R)) :
    IsEquivalenceBetween D {b | ∃ x ∈ Q, ∃ e : Edge (R.app _ x) b, IsInvertibleEdge e} Q := by
  let T : Set (B _⦋0⦌) := {b | ∃ x ∈ Q, ∃ e : Edge (R.app _ x) b, IsInvertibleEdge e}
  have hD : ∀ x : A _⦋0⦌, D.app _ (R.app _ x) = x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h _) x
  let R' : (InfinityCat.fullSubcomplex A Q : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex B T : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex A Q).ι ≫ R) (range_le_fullSubcomplex _ fun x =>
      ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2, Edge.id _, isInvertibleEdge_id _⟩)
  let D' : (InfinityCat.fullSubcomplex B T : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex A Q : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex B T).ι ≫ D) (range_le_fullSubcomplex _ fun y => by
      obtain ⟨x, hx, e, he⟩ := (vertex_mem_fullSubcomplex_iff _).1 y.2
      exact hQ (e.map D) (he.map D) (Set.mem_of_eq_of_mem (hD x) hx))
  refine ⟨D', Subcomplex.lift_ι _ _, ?_⟩
  have hR' : IsEquivalence R' := by
    refine isEquivalence_of_isFullyFaithful_of_essSurj
      (isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcomplex_ι T) hR) fun y => ?_
    obtain ⟨x, hx, e, he⟩ := (vertex_mem_fullSubcomplex_iff _).1 y.2
    have hx' : R.app _ x ∈ T := ⟨x, hx, Edge.id _, isInvertibleEdge_id _⟩
    let e' : Edge (X := (InfinityCat.fullSubcomplex B T : SSet.{u}))
        ⟨R.app _ x, (vertex_mem_fullSubcomplex_iff _).2 hx'⟩ y :=
      Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e hx' ((vertex_mem_fullSubcomplex_iff _).1 y.2)⟩
        (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
    exact ⟨⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩, e', isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (X := (InfinityCat.fullSubcomplex B T : SSet.{u})) e'.edge) rfl
      (isInvertibleEdge_fullSubcomplex _ (isInvertibleEdge_of_edge_eq (f := e) rfl he))⟩
  refine hR'.of_comp_left ?_
  have h' : R' ≫ D' = 𝟙 _ := (cancel_mono (InfinityCat.fullSubcomplex A Q).ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc, h,
      Category.comp_id, Category.id_comp])
  exact h' ▸ isEquivalence_of_isIso _

/-- A member of the tuples of simplices with a common image. -/
def fibreMember (f : U ⟶ K) (m : SimplexCategory) (a : Fin (m.len + 1)) :
    fibrePowerObj f m ⟶ U where
  app _ := ↾fun p => p.1.2 a
  naturality _ _ _ := rfl

/-- The tuples with equal members. -/
def fibreDiagonal (f : U ⟶ K) (m : SimplexCategory) : U ⟶ fibrePowerObj f m where
  app n := ↾fun u => ⟨(f.app n u, fun _ => u), fun _ => rfl⟩
  naturality n l φ := by
    refine ConcreteCategory.hom_ext _ _ fun u => ?_
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun _ => ?_)
    · exact NatTrans.naturality_apply f φ u
    · rfl

theorem fibreDiagonal_member (f : U ⟶ K) (m : SimplexCategory) (a : Fin (m.len + 1)) :
    fibreDiagonal f m ≫ fibreMember f m a = 𝟙 U := rfl

theorem fibreMember_comp (f : U ⟶ K) (m : SimplexCategory) (a : Fin (m.len + 1)) :
    fibreMember f m a ≫ f = fibrePowerObj.image f m := by
  ext n p
  exact p.2 a

/-- Reindexing of tuples. -/
abbrev fibreReindex (f : U ⟶ K) {m n : SimplexCategory} (θ : n ⟶ m) :
    fibrePowerObj f m ⟶ fibrePowerObj f n :=
  (strictFibrePower f).map (AsSmall.up.map θ.op)

theorem fibreReindex_member (f : U ⟶ K) {m n : SimplexCategory} (θ : n ⟶ m) (a : Fin (n.len + 1)) :
    fibreReindex f θ ≫ fibreMember f n a = fibreMember f m (θ.toOrderHom a) := rfl

theorem fibreMember_comp_comp (f : U ⟶ K) (m : SimplexCategory) (a : Fin (m.len + 1)) (v : K ⟶ S) :
    fibreMember f m a ≫ f ≫ v = fibrePowerObj.image f m ≫ v := by
  rw [← Category.assoc, fibreMember_comp]

theorem exists_invertible_of_eq {x x' y y' : X _⦋0⦌} (h : x = x') (h' : y = y')
    (hx : ∃ e : Edge x y, IsInvertibleEdge e) : ∃ e : Edge x' y', IsInvertibleEdge e :=
  h ▸ h' ▸ hx

section Restricted

variable {C D : SSet.{u}} {v : K ⟶ S} {w : C ⟶ S} {w' : D ⟶ S} {r : C ⟶ K} {h : r ≫ v = w}
  {Q : Set ((sectionsOver q v : SSet.{u}) _⦋0⦌)}

/-- The sections equivalent to restrictions of given ones. -/
def restrictedSections (r : C ⟶ K) (h : r ≫ v = w)
    (Q : Set ((sectionsOver q v : SSet.{u}) _⦋0⦌)) : Set ((sectionsOver q w : SSet.{u}) _⦋0⦌) :=
  {x | ∃ M ∈ Q, ∃ e : Edge ((restriction q r h).app _ M) x, IsInvertibleEdge e}

theorem restrictedSections_of_edge (hq : InnerFibration q)
    {x y : (sectionsOver q w : SSet.{u}) _⦋0⦌} (e : Edge x y) (he : IsInvertibleEdge e)
    (hx : x ∈ restrictedSections r h Q) : y ∈ restrictedSections r h Q := by
  have := MarkedPair.quasicategory_sectionsOver hq w
  obtain ⟨M, hM, e', he'⟩ := hx
  exact ⟨M, hM, exists_invertible_composite_edge he' he⟩

theorem restriction_restriction_app {t : D ⟶ C} (ht : t ≫ w = w') (hr : r ≫ v = w) {r₁ : D ⟶ K}
    (h₁ : t ≫ r = r₁) (hr₁ : r₁ ≫ v = w') (M : (sectionsOver q v : SSet.{u}) _⦋0⦌) :
    (restriction q t ht).app (op ⦋0⦌) ((restriction q r hr).app (op ⦋0⦌) M) =
      (restriction q r₁ hr₁).app (op ⦋0⦌) M := by
  subst h₁
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (MarkedPair.restriction_comp (q := q) hr ht) (op ⦋0⦌)) M
  exact h

theorem restriction_mem_restrictedSections {s : D ⟶ C} (hs : s ≫ w = w') {r' : D ⟶ K}
    (hr' : s ≫ r = r') (h' : r' ≫ v = w') {x : (sectionsOver q w : SSet.{u}) _⦋0⦌}
    (hx : x ∈ restrictedSections r h Q) :
    (restriction q s hs).app _ x ∈ restrictedSections r' h' Q := by
  obtain ⟨M, hM, e, he⟩ := hx
  exact ⟨M, hM, exists_invertible_of_eq (restriction_restriction_app hs h hr' h' M) rfl
    ⟨e.map (restriction q s hs), he.map (restriction q s hs)⟩⟩

/-- Sections equivalent to restrictions along the identity. -/
theorem restrictedSections_id (hQ : ∀ {x y : (sectionsOver q v : SSet.{u}) _⦋0⦌} (e : Edge x y),
    IsInvertibleEdge e → x ∈ Q → y ∈ Q) (h : 𝟙 K ≫ v = v) :
    restrictedSections (𝟙 K) h Q = Q := by
  have hid : ∀ M, (restriction q (𝟙 K) h).app (op ⦋0⦌) M = M := fun M =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (MarkedPair.restriction_id q v) (op ⦋0⦌)) M
  refine Set.ext fun x => ⟨fun ⟨M, hM, e, he⟩ => hQ e he ((hid M).symm ▸ hM), fun hx =>
    ⟨x, hx, exists_invertible_of_eq (hid x).symm rfl ⟨Edge.id x, isInvertibleEdge_id x⟩⟩⟩

/-- Restriction along a section of a map along which restriction is fully faithful on a class. -/
theorem isEquivalenceBetween_restriction_section (hq : InnerFibration q) {t : K ⟶ C}
    (ht : t ≫ r = 𝟙 K)
    (hQ : ∀ {x y : (sectionsOver q v : SSet.{u}) _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e → x ∈ Q → y ∈ Q) (hr : r ≫ v = w)
    (hff : InfinityCat.IsFullyFaithful ((InfinityCat.fullSubcomplex _ Q).ι ≫ restriction q r hr))
    {v' : K ⟶ S} (hv' : t ≫ w = v') (hv : 𝟙 K ≫ v = v') :
    IsEquivalenceBetween (restriction q t hv') (restrictedSections r hr Q)
      (restrictedSections (𝟙 K) hv Q) := by
  obtain rfl : v = v' := (Category.id_comp v).symm.trans hv
  have := MarkedPair.quasicategory_sectionsOver hq v
  have := MarkedPair.quasicategory_sectionsOver hq w
  rw [restrictedSections_id hQ]
  have hid : ∀ {g : K ⟶ K} (_ : g = 𝟙 K) (hg : g ≫ v = v), restriction q g hg = 𝟙 _ := by
    rintro _ rfl _
    exact MarkedPair.restriction_id q v
  exact isEquivalenceBetween_of_retract
    ((MarkedPair.restriction_comp hr hv').trans (hid ht _)) hQ hff

/-- Maps with equivalent restrictions give the same class. -/
theorem restrictedSections_congr (hq : InnerFibration q) {r' : C ⟶ K} (hr : r ≫ v = w)
    (hr' : r' ≫ v = w) (hinv : ∀ M ∈ Q, ∃ e : Edge ((restriction q r hr).app _ M)
      ((restriction q r' hr').app _ M), IsInvertibleEdge e) :
    restrictedSections r' hr' Q = restrictedSections r hr Q := by
  have := MarkedPair.quasicategory_sectionsOver hq w
  refine Set.ext fun x => ⟨fun ⟨M, hM, e, he⟩ => ?_, fun ⟨M, hM, e, he⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := hinv M hM
    exact ⟨M, hM, exists_invertible_composite_edge hi he⟩
  · obtain ⟨i, hi⟩ := hinv M hM
    obtain ⟨i', hi'⟩ := exists_isInvertibleEdge_symm hi
    exact ⟨M, hM, exists_invertible_composite_edge hi' he⟩

/-- Equivalences of restrictions can be restricted. -/
theorem exists_invertible_restriction {t : D ⟶ C} (ht : t ≫ w = w') {r' : C ⟶ K} {hr : r ≫ v = w}
    {hr' : r' ≫ v = w} {r₁ r₁' : D ⟶ K} (h₁ : t ≫ r = r₁) (h₁' : t ≫ r' = r₁') (hr₁ : r₁ ≫ v = w')
    (hr₁' : r₁' ≫ v = w') {M : (sectionsOver q v : SSet.{u}) _⦋0⦌}
    (h : ∃ e : Edge ((restriction q r hr).app _ M) ((restriction q r' hr').app _ M),
      IsInvertibleEdge e) :
    ∃ e : Edge ((restriction q r₁ hr₁).app _ M) ((restriction q r₁' hr₁').app _ M),
      IsInvertibleEdge e := by
  obtain ⟨e, he⟩ := h
  exact exists_invertible_of_eq (restriction_restriction_app ht hr h₁ hr₁ M)
    (restriction_restriction_app ht hr' h₁' hr₁' M)
    ⟨e.map (restriction q t ht), he.map (restriction q t ht)⟩

/-- Restriction along the identity detects the class. -/
theorem restriction_id_mem_restrictedSections
    (hQ : ∀ {x y : (sectionsOver q v : SSet.{u}) _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e → x ∈ Q → y ∈ Q) {v' : K ⟶ S} (hv : 𝟙 K ≫ v = v')
    (s : (sectionsOver q v : SSet.{u}) _⦋0⦌) :
    (restriction q (𝟙 K) hv).app _ s ∈ restrictedSections (𝟙 K) hv Q ↔ s ∈ Q := by
  obtain rfl : v = v' := (Category.id_comp v).symm.trans hv
  rw [restrictedSections_id hQ, MarkedPair.restriction_id]
  rfl

/-- Restriction along a composite with a map that has a section detects the class. -/
theorem restriction_comp_mem_restrictedSections {L : SSet.{u}} {z : L ⟶ S}
    (hQ : ∀ {x y : (sectionsOver q v : SSet.{u}) _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e → x ∈ Q → y ∈ Q) {g : K ⟶ L} (hg : g ≫ z = v) {i : C ⟶ L}
    (hi : r ≫ g = i) (hiz : i ≫ z = w) (hr : r ≫ v = w) {t : K ⟶ C} (ht : t ≫ r = 𝟙 K)
    (s : (sectionsOver q z : SSet.{u}) _⦋0⦌) :
    (restriction q i hiz).app _ s ∈ restrictedSections r hr Q ↔
      (restriction q g hg).app _ s ∈ Q := by
  have htv : t ≫ w = v := by rw [← hr, ← Category.assoc, ht, Category.id_comp]
  refine ⟨fun hs => ?_, fun hs => ⟨_, hs, exists_invertible_of_eq
    (restriction_restriction_app hr hg hi hiz s).symm rfl ⟨Edge.id _, isInvertibleEdge_id _⟩⟩⟩
  have h := restriction_mem_restrictedSections htv ht (Category.id_comp v) hs
  rw [restrictedSections_id hQ, restriction_restriction_app htv hiz (r₁ := g)
    (by rw [← hi, ← Category.assoc, ht, Category.id_comp]) hg] at h
  exact h

end Restricted

/-- **Invariant sections descend.** -/
theorem isEquivalenceBetween_restriction_of_invariant [Quasicategory S] [Quasicategory K]
    {f : U ⟶ K} (hf : leftFibrations f) (hsurj : ∀ z : K _⦋0⦌, ∃ u, f.app _ u = z)
    (hq : IsCoCartesianFibration q) {v : K ⟶ S} {Q : Set ((sectionsOver q (f ≫ v) : SSet.{u}) _⦋0⦌)}
    (hQ : ∀ {x y : (sectionsOver q (f ≫ v) : SSet.{u}) _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e → x ∈ Q → y ∈ Q)
    (hinv : ∀ M ∈ Q, ∃ e : Edge
      ((restriction q (fibreMember f ⦋1⦌ 0) (fibreMember_comp_comp f _ _ v)).app _ M)
      ((restriction q (fibreMember f ⦋1⦌ 1) (fibreMember_comp_comp f _ _ v)).app _ M),
        IsInvertibleEdge e)
    (hff : ∀ m : SimplexCategory, InfinityCat.IsFullyFaithful ((InfinityCat.fullSubcomplex _ Q).ι ≫
      restriction q (fibreMember f m 0) (fibreMember_comp_comp f _ _ v))) :
    IsEquivalenceBetween (restriction q f (rfl : f ≫ v = f ≫ v))
      {s | (restriction q f (rfl : f ≫ v = f ≫ v)).app _ s ∈ Q} Q := by
  let J := AsSmall.{u} SimplexCategory
  let ε := fibreTuplesImage f cechLevel
  let P₀ : Jᵒᵖ ⥤ SSet.{u} := (Functor.const Jᵒᵖ).obj U
  let ε₀ : P₀ ⟶ (Functor.const Jᵒᵖ).obj U := 𝟙 _
  let α : P₀ ⟶ fibreTuples f cechLevel :=
    { app := fun i => fibreDiagonal f (cechLevel.obj i.unop)
      naturality := fun _ _ _ => rfl }
  have hv := fun (m : SimplexCategory) (a : Fin (m.len + 1)) => fibreMember_comp_comp f m a v
  -- all members give the same classes
  have hmem : ∀ (m : SimplexCategory) (a : Fin (m.len + 1)),
      restrictedSections (fibreMember f m a) (hv m a) Q =
        restrictedSections (fibreMember f m 0) (hv m 0) Q := fun m a => by
    refine restrictedSections_congr hq.1 _ _ fun M hM => ?_
    exact exists_invertible_restriction (t := fibreReindex f
        (SimplexCategory.mkOfLe (n := m.len) 0 a (Fin.zero_le a)))
      (w := fibrePowerObj.image f ⦋1⦌ ≫ v) rfl
      (fibreReindex_member f _ 0) (fibreReindex_member f _ 1) _ _ (hinv M hM)
  have := isEquivalenceBetween_restriction_of_levels hq α f (rfl : f ≫ v = f ≫ v) (ε := ε)
    (ε₀ := ε₀) (fun _ => rfl) (fun _ => rfl) (descends_desc_fibreTuples hf hsurj hq v)
    (descends_desc_const hq.1 _)
    (Q := fun j => restrictedSections (fibreMember f (cechLevel.obj j) 0) (hv _ _) Q)
    (Q₀ := fun j => restrictedSections (𝟙 U) rfl Q)
    (fun j {x y} e he hx => restrictedSections_of_edge hq.1 e he hx)
    (fun j {x y} e he hx => restrictedSections_of_edge hq.1 e he hx)
    (fun {i j} φ x hx => Set.mem_of_mem_of_subset (restriction_mem_restrictedSections _
      (fibreReindex_member f (cechLevel.map φ) 0) (hv _ _) hx) (hmem _ _).subset)
    (fun {i j} φ x hx => restriction_mem_restrictedSections _ (Category.id_comp (𝟙 U)) _ hx)
    (fun j => isEquivalenceBetween_restriction_section hq.1 (fibreDiagonal_member f _ 0) hQ
      (hv _ _) (hff _) _ _)
  convert this using 1
  · refine Set.ext fun s => ⟨fun hs j => ?_, fun hs => ?_⟩
    · exact (restriction_comp_mem_restrictedSections hQ rfl (fibreMember_comp f _ 0) rfl (hv _ _)
        (fibreDiagonal_member f _ 0) s).2 hs
    · exact (restriction_comp_mem_restrictedSections hQ rfl (fibreMember_comp f _ 0) rfl (hv _ _)
        (fibreDiagonal_member f _ 0) s).1 (hs (AsSmall.up.obj ⦋0⦌))
  · refine Set.ext fun s => ⟨fun hs j => ?_, fun hs => ?_⟩
    · exact (restriction_id_mem_restrictedSections hQ _ s).2 hs
    · exact (restriction_id_mem_restrictedSections hQ _ s).1 (hs (AsSmall.up.obj ⦋0⦌))

end SatakeTheory
