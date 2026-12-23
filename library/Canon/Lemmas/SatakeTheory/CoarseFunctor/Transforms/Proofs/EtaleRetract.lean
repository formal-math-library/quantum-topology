import Canon.Lemmas.LanglandsTheory.HalfTwist.NegatedSection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.EtaleGraph
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ClopenExtension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemePoints

/-!
# Direct images along maps that are étale on an open set

Let a proper map of schemes be étale on an open set.  Then the restriction of a crystal to this set
is a retract of the inverse image of its direct image, since the graph of the set is open and closed
in the fibre product.

## Main results

* `SatakeTheory.Transforms.IsPushed.exists_retract`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open AlgebraicGeometry (Spec IsProper IsOpenImmersion IsSeparated LocallyOfFiniteType QuasiCompact
  Etale)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {S T U : Over (Spec (.of k))}
  {Z E E' E'' : ClassicalPrestack k} {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints T).toBasedCategory}
  {s' : E'.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t' : E'.toBasedCategory ⥤ᵇ (schemePoints S).toBasedCategory}
  {s'' : E''.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t'' : E''.toBasedCategory ⥤ᵇ (schemePoints U).toBasedCategory}
  {A : Type u} [CommRing A] [Algebra k A]

omit [CharZero k] in
/-- **The fibre product**, with the graph as an open and closed part. -/
theorem exists_graph (hE : IsProduct s t) (hE' : IsProduct s' t') (hE'' : IsProduct s'' t'')
    (p : S ⟶ T) (j : U ⟶ S) [IsProper p.left] [IsOpenImmersion j.left]
    (hp : Etale (j.left ≫ p.left)) [IsSeparated T.hom] [LocallyOfFiniteType T.hom]
    [QuasiCompact T.hom] {f : E'.toBasedCategory ⥤ᵇ E.toBasedCategory} (hf : f.comp s = s')
    (hf' : f.comp t = t'.comp (schemeMap p)) {i : E''.toBasedCategory ⥤ᵇ E'.toBasedCategory}
    (hi : i.comp s' = s'') (hi' : i.comp t' = t''.comp (schemeMap j)) :
    ∃ (W : ClassicalPrestack k) (q : W.toBasedCategory ⥤ᵇ E'.toBasedCategory)
      (r : W.toBasedCategory ⥤ᵇ E''.toBasedCategory) (Δ : E''.toBasedCategory ⥤ᵇ W.toBasedCategory)
      (O : Set W.obj), IsCartesian q r f (i.comp f) ∧ Δ.comp q = i ∧ Δ.comp r = BasedFunctor.id _ ∧
        (∀ a b, Function.Bijective (Δ.map : (a ⟶ b) → _)) ∧ CutOut W (Set.range Δ.obj) O ∧
          CutOut W O (Set.range Δ.obj) := by
  let Q := Limits.pullback (j ≫ p) p
  let a : Q ⟶ U := Limits.pullback.fst (j ≫ p) p
  let b : Q ⟶ S := Limits.pullback.snd (j ≫ p) p
  let δ : U ⟶ Q := Limits.pullback.lift (𝟙 U) j (by simp)
  have sq : IsPullback a b (j ≫ p) p := IsPullback.of_hasPullback _ _
  have hδa : δ ≫ a = 𝟙 U := Limits.pullback.lift_fst _ _ _
  have hδb : δ ≫ b = j := Limits.pullback.lift_snd _ _ _
  obtain ⟨_, ho, _, _, _⟩ := isClosedImmersion_graph sq hp hδa hδb
  let sW := fiberProductFst Z.toFinal (schemePoints Q).toFinal
  let tW := fiberProductSnd Z.toFinal (schemePoints Q).toFinal
  have hW : IsProduct sW tW := isProduct_prod Z (schemePoints Q)
  obtain ⟨r, hr, hr'⟩ := hE''.exists_lift sW (tW.comp (schemeMap a))
  obtain ⟨q, hq, hq'⟩ := hE'.exists_lift sW (tW.comp (schemeMap b))
  obtain ⟨Δ, hΔ, hΔ'⟩ := hW.exists_lift s'' (t''.comp (schemeMap δ))
  have h₁ := hE''.isCartesian hW hr hr'
  have h₂ := isCartesian_schemeMap sq
  have h₃ := hE.isCartesian hE' hf hf'
  have hg : (i.comp f).comp t = t''.comp (schemeMap (j ≫ p)) := by
    rw [← schemeMap_comp]
    exact (congrArg i.comp hf').trans (congrArg (·.comp (schemeMap p)) hi')
  have hrq : r.comp (i.comp f) = q.comp f := by
    refine hE.hom_ext ?_ ?_
    · have e₁ : (r.comp (i.comp f)).comp s = r.comp s'' :=
        congrArg r.comp ((congrArg i.comp hf).trans hi)
      have e₂ : (q.comp f).comp s = q.comp s' := congrArg q.comp hf
      rw [e₁, e₂, hr, hq]
    · have e₁ : (r.comp (i.comp f)).comp t = tW.comp (schemeMap (a ≫ j ≫ p)) := by
        rw [← schemeMap_comp]
        exact (congrArg r.comp hg).trans (congrArg (·.comp (schemeMap (j ≫ p))) hr')
      have e₂ : (q.comp f).comp t = tW.comp (schemeMap (b ≫ p)) := by
        rw [← schemeMap_comp]
        exact (congrArg q.comp hf').trans (congrArg (·.comp (schemeMap p)) hq')
      rw [e₁, e₂, sq.w]
  have hcart : IsCartesian q r f (i.comp f) := by
    refine IsPullback.flip (IsPullback.of_bot ?_ (congrArg ClassicalPrestack.pointsMap hrq) h₃)
    have h₄ := IsPullback.paste_vert h₁ h₂
    have e₁ : ClassicalPrestack.pointsMap tW ≫ ClassicalPrestack.pointsMap (schemeMap b) =
        ClassicalPrestack.pointsMap q ≫ ClassicalPrestack.pointsMap t' :=
      congrArg ClassicalPrestack.pointsMap hq'.symm
    have e₂ : ClassicalPrestack.pointsMap t'' ≫ ClassicalPrestack.pointsMap (schemeMap (j ≫ p)) =
        ClassicalPrestack.pointsMap (i.comp f) ≫ ClassicalPrestack.pointsMap t :=
      congrArg ClassicalPrestack.pointsMap hg.symm
    exact e₁ ▸ e₂ ▸ h₄
  have hm := (hW.isCartesian hE'' hΔ hΔ').mem_range_iff
  have : Mono δ := Over.mono_of_mono_left _
  refine ⟨Z.prod (schemePoints Q), q, r, Δ, pointsLandingIn tW (Set.range δ.left)ᶜ, hcart, ?_, ?_,
    (hW.isCartesian hE'' hΔ hΔ').bijective_map (LanglandsTheory.bijective_map_ofFunctorMap _
      fun _ _ _ => (cancel_mono δ).1), ?_, ?_⟩
  · refine hE'.hom_ext ?_ ?_
    · have e₁ : (Δ.comp q).comp s' = s'' := (congrArg Δ.comp hq).trans hΔ
      rw [e₁, hi]
    · have e₁ : (Δ.comp q).comp t' = t''.comp (schemeMap (δ ≫ b)) := by
        rw [← schemeMap_comp]
        exact (congrArg Δ.comp hq').trans (congrArg (·.comp (schemeMap b)) hΔ')
      rw [e₁, hδb, hi']
  · refine hE''.hom_ext ?_ ?_
    · exact (congrArg Δ.comp hr).trans hΔ
    · have e₁ : (Δ.comp r).comp t'' = t''.comp (schemeMap (δ ≫ a)) := by
        rw [← schemeMap_comp]
        exact (congrArg Δ.comp hr').trans (congrArg (·.comp (schemeMap a)) hΔ')
      rw [e₁, hδa, schemeMap_id]
      rfl
  · refine (cutOut_pointsLandingIn tW
      δ.left.isClosedEmbedding.isClosed_range.isOpen_compl).congr (fun c hc => ?_) fun _ _ => .rfl
    rw [compl_compl]
    exact (hm c hc).symm
  · exact (cutOut_pointsLandingIn tW ho).congr (fun _ _ => .rfl)
      fun c hc => (hm c hc).symm

/-- **Retracts of direct images** along maps that are étale on an open set. -/
theorem IsPushed.exists_retract (hE : IsProduct s t) (hE' : IsProduct s' t')
    (hE'' : IsProduct s'' t'') (p : S ⟶ T) (j : U ⟶ S) [IsProper p.left] [IsOpenImmersion j.left]
    (hp : Etale (j.left ≫ p.left)) [IsSeparated T.hom] [LocallyOfFiniteType T.hom]
    [QuasiCompact T.hom] {f : E'.toBasedCategory ⥤ᵇ E.toBasedCategory} (hf : f.comp s = s')
    (hf' : f.comp t = t'.comp (schemeMap p)) {i : E''.toBasedCategory ⥤ᵇ E'.toBasedCategory}
    (hi : i.comp s' = s'') (hi' : i.comp t' = t''.comp (schemeMap j)) {M : Crystals E'}
    {α : A →ₐ[k] End M} {V : Crystals E} {β : A →ₐ[k] End V} (h : IsPushed f α β) :
    ∃ (a : (Crystals.pull i).obj M ⟶ (Crystals.pull (i.comp f)).obj V)
      (b : (Crystals.pull (i.comp f)).obj V ⟶ (Crystals.pull i).obj M), a ≫ b = 𝟙 _ ∧
        (∀ x, mapAction (Crystals.pull i) α x ≫ a =
          a ≫ mapAction (Crystals.pull (i.comp f)) β x) ∧
        ∀ x, mapAction (Crystals.pull (i.comp f)) β x ≫ b =
          b ≫ mapAction (Crystals.pull i) α x := by
  have hd : HasDirectImages f := (hasDirectImages_schemeMap p).of_isCartesian
    (IsPullback.flip (hE.isCartesian hE' hf hf'))
  obtain ⟨W, q, r, Δ, O, hcart, rfl, hr, hff, hS, hO⟩ :=
    exists_graph hE hE' hE'' p j hp hf hf' hi hi'
  obtain ⟨η, hη, hηα⟩ := h.baseChange hd hcart
  have hr' : deRhamMap Δ ≫ deRhamMap r = 𝟙 _ :=
    (LanglandsTheory.deRhamMap_comp_eq Δ r).trans ((congrArg deRhamMap hr).trans
      (LanglandsTheory.deRhamMap_basedId _))
  obtain ⟨ε, -⟩ := LanglandsSpectral.exists_colourPullback_id hr'
  obtain ⟨K, hK, ⟨e⟩⟩ := exists_isLocalObject hff hS hO ((Crystals.pull q).obj M)
  obtain ⟨a, b, hab, h⟩ := hη.exists_retract (eqToIso (Crystals.pull_comp Δ q)) ε hK e
  exact ⟨a, b, hab, fun x => (h _ _ (hηα x)).1, fun x => (h _ _ (hηα x)).2⟩

end SatakeTheory.Transforms
