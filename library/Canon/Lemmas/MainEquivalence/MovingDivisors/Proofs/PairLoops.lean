import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushedLoops
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedFamilies
import Canon.Lemmas.MainEquivalence.Push.PrecomposedPushes
import Canon.Lemmas.MainEquivalence.Push.SectionsOverBase

/-!
# The loops of a pair of bundles whose pushes have one push

Let the bundle `Y` be the push of `Z`, and let the bundle `E` be the push of `Y` and of `Z₀`. The
bundles `Z` and `Z₀` give a pair of bundles for the reductive group, with an isomorphism off the
zeros of the section. Over an extension at which the section has framed points of zeros, the
isomorphism is given by translations times loops of the unipotent radical, and `Z₀` is `Y` if these
loops are arcs.

## Main results

* `MainEquivalence.TypePush.Push.comp_partArrow`
* `SatakeTheory.MainEquivalence.exists_hasLoops_of_pushPair`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.MainEquivalence SatakeTheory.OneLabel SatakeTheory.OpenWindow
open LanglandsTheory.BunPicard (inducedFunctor inducedAlong)
open DerivedGeometry.ClassicalPrestack

namespace MainEquivalence.TypePush

variable {k : Type u} [CommRing k] {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P]
  [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] (j : P ⟶ G) [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {c : Contraction P} {c' : Contraction M}
  {V V₀ : BunPoint X M} {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}

/-- The map from a bundle on the part off the zeros of a section to that of a base change. -/
abbrev _root_.MainEquivalence.SectionOfLine.partBundleMap (s : SectionOfLine ℓ)
    {E E' : BunPoint X G} (n : E ⟶ E') {g : E.algebra ⟶ S} {f : S ⟶ E'.algebra}
    (h : g ≫ f = n.map) :
    s.partBundle E g ⟶ .restriction s.partToCurve E' f :=
  s.partBundleHom h ((MapOver.ofPullback E'.torsor (s.partMap f)).comp n.torsor)

/-- **The arrow to a bundle with a push**, after a base change of the push. -/
theorem Push.comp_partArrow {Z : BundlesOfType X π V} {E₀ E₁ : BundlesOfType X π V₀}
    (p : t.Push c Z E₁) (r : t.SectionMap s) (n : E₀ ⟶ E₁) {f : S ⟶ V₀.algebra}
    (hf : f ≫ t.base = r.base) {g : E₀.right.algebra ⟶ S}
    (hg : g ≫ f ≫ E₁.hom.map = ((inducedFunctor X j).map n.right).map)
    (h : g ≫ r.base ≫ Z.hom.map = (p.precomp n).base) :
    s.partBundleMap ((inducedFunctor X j).map n.right) hg ≫ p.partArrow r j hf =
      (p.precomp n).inducedArrow r j h := by
  refine s.partBundle_hom_ext (E := (inducedFunctor X j).obj E₀.right) (g := g) ?_
  have h₁ := s.partBundleHom_fst (E := (inducedFunctor X j).obj E₀.right) hg
    ((MapOver.ofPullback ((inducedFunctor X j).obj E₁.right).torsor
      (s.partMap (f ≫ E₁.hom.map))).comp ((inducedFunctor X j).map n.right).torsor)
  have h₂ := s.partBundleHom_fst (E := (inducedFunctor X j).obj E₀.right) h
    (inducedRestriction j ((p.precomp n).toPushed r))
  have h₃ : (p.partArrow r j hf).torsor.hom ≫
      ((inducedFunctor X j).obj E₁.right).torsor.pullbackFst (s.partMap (f ≫ E₁.hom.map)) =
        (inducedRestriction j (p.toPushed r)).hom :=
    MapOver.lift_hom_fst _ _ _ (familyPullbackMap_toCurve _ _ _)
  refine Eq.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁)) (Eq.trans ?_ h₂.symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
  exact (p.inducedRestriction_precomp r j n).symm

/-- **The zeros of the section of a type** over a bundle, and their orders, are those of the section
over the base. -/
theorem SectionMap.hasZeros_and_hasOrder {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] {X M : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    [GrpObj M] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
    {π : hopfGroup k H ⟶ M} [IsMonHom π] {c' : Contraction M} {V V₀ : BunPoint X M}
    {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    (r : t.SectionMap s) [IsIso t.base] [IsIso r.base] {E₀ E : BundlesOfType X π V₀}
    {g : E₀.right.algebra ⟶ S}
    (hg : E₀.hom.map ≫ g ≫ r.base = t.base) (m : E₀ ⟶ E) {f : S ⟶ E.right.algebra}
    (hf : g ≫ f = m.right.map) {J : Type u} [Fintype J] {F : J → FramedPoint E.right} {n : J → ℕ}
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros
      fun i : Σ i, Fin (n i) => (F i.1).point)
    (hs : ∀ i, (F i).HasOrder (AlgHom.id k _) (s.pullback (X ◁ (algSpec (.of k)).map f.op)) (n i)) :
    (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).HasZeros
      (fun i : Σ i, Fin (n i) => (F i.1).point) ∧
    ∀ i, (F i).HasOrder (AlgHom.id k _)
      (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)) (n i) := by
  obtain ⟨e, he⟩ := r.exists_mapOver hg m hf
  refine ⟨hz.of_mapOver rfl (.ofPullback _ _) e rfl he, fun i => (hs i).of_mapOver
    (e.lift (.ofPullback _ _) (𝟙 _) (Category.id_comp _)) ?_⟩
  exact (congrArg (_ ≫ ·) he.symm).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ s.toFun) (MapOver.lift_hom_fst ..)))

end MainEquivalence.TypePush

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence PartialBundle TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

section Triangles

variable {C : Type*} [Category* C] {A B D S : C} {a : B ⟶ A} {g : A ⟶ S} {r : S ⟶ D} [IsIso r]
  {t : B ⟶ D} [IsIso t]

private theorem comp_inv_comp_comp (h : a ≫ g ≫ r = t) {B' : C} {e : S ⟶ B'} {m : A ⟶ B'}
    (he : g ≫ e = m) : (r ≫ inv t) ≫ a ≫ m = e := by
  have h' : a ≫ g = t ≫ inv r := by rw [← h]; simp
  rw [← he, reassoc_of% h']
  simp

/-- Maps that agree after an isomorphism. -/
theorem comp_eq_of_triangles (h : a ≫ g ≫ r = t) {B' : C} {r' : S ⟶ B'} {t' : D ⟶ B'}
    (h' : a ≫ g ≫ r' = t ≫ t') : r ≫ t' = r' := by
  rw [← comp_inv_comp_comp h rfl (e := r'), h']
  simp

private theorem comp_comp_inv_eq_of_comp {A' B' Z : C} {m : A ⟶ A'} {θ : A' ⟶ B'} {e : S ⟶ B'}
    (hθ : m ≫ θ = g ≫ e) {x : S ⟶ Z} {ω : Z ≅ B'} (hx : x ≫ ω.hom = e) {b : A ⟶ Z}
    (h : g ≫ x = b) : m ≫ θ ≫ ω.inv = b := by
  rw [reassoc_of% hθ, ← hx, Category.assoc, ω.hom_inv_id, Category.comp_id, h]

end Triangles

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)}
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k} {c₁ c c₀ : Contraction P.borelGroup}
  {c₁' c' c₀' : Contraction P.torusGroup} (hc₁' : c₁'.act = snd _ _) (hc₀' : c₀'.act = snd _ _)
  (hc₀ : c₀.IsCompatible c₀' (groupMap r)) {ν₁ ν₀ : Λ →+ ℤ} (hcν₁ : c₁.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₁).comp P.torusRestriction))
  (hcν₀ : c₀.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₀).comp P.torusRestriction))
  {V V₀ V₁ : BunPoint X P.torusGroup} {t : TypePush c' V V₀} {t₀ : TypePush c₀' V₀ V₁}
  [IsIso t.base] [IsIso t₀.base] {h' : c₁'.IsComposite c' c₀'}
  {l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
  {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r₁ : (t.trans h' t₀ l hl).SectionMap s) (r₀ : t₀.SectionMap s) [IsIso r₁.base] [IsIso r₀.base]

include hev htor hr hc₁' hc₀' hc₀ hcν₁ hcν₀ in
/-- **The loops of a pair of bundles whose pushes have one push.** Let the bundle `Y` be the push of
`Z`, and let `E₁` be the push of `Y` and of `Z₀`. Let `E` be an extension of `E₁` with framed points
at the zeros of the section. Then the bundles `Q` and `Q₀` of a pair over `E` that `Z` and `Z₀` give
differ at these points by translations times loops of the unipotent radical. If these loops are
arcs, there is a map from `Y` to `Z₀` over the push. -/
theorem exists_hasLoops_of_pushPair [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {E₁ : BundlesOfType X (groupMap r) V₁} {g : E₁.right.algebra ⟶ S}
    (hg₁ : E₁.hom.map ≫ g ≫ r₁.base = (t.trans h' t₀ l hl).base)
    (hg₀ : E₁.hom.map ≫ g ≫ r₀.base = t₀.base)
    -- the bundles with a push
    {Z : BundlesOfType X (groupMap r) V} {Y Z₀ : BundlesOfType X (groupMap r) V₀}
    (p : t.Push c Z Y) [IsIso p.base] (q : t₀.Push c₀ Y E₁) (h : c₁.IsComposite c c₀)
    {p₁ : (t.trans h' t₀ l hl).Push c₁ Z E₁} (hp : p.trans h q = p₁) {p₀ : t₀.Push c₀ Z₀ E₁}
    -- a pair of bundles
    {Q Q₀ : BunPoint X (hopfGroup k H)} {e : S ⟶ Q.algebra} {e₀ : S ⟶ Q₀.algebra}
    {w : (inducedFunctor X P.borelInclusion).obj Z.right ⟶ Q} [IsIso w.map]
    {hw : (r₁.base ≫ Z.hom.map) ≫ w.map = e}
    {w₀ : (inducedFunctor X P.borelInclusion).obj Z₀.right ⟶ Q₀} [IsIso w₀.map]
    {hw₀ : (r₀.base ≫ Z₀.hom.map) ≫ w₀.map = e₀}
    {γ : restriction (p := s.partToBase) s.partToCurve Q e ⟶ restriction s.partToCurve Q₀ e₀}
    [IsIso γ.map] {h₁ : g ≫ r₁.base ≫ Z.hom.map = p₁.base}
    {h₀ : g ≫ r₀.base ≫ Z₀.hom.map = p₀.base}
    (hγ : (p₁.inducedArrow r₁ P.borelInclusion h₁ ≫ restrictionMap s.partToCurve w hw) ≫ γ =
      p₀.inducedArrow r₀ P.borelInclusion h₀ ≫ restrictionMap s.partToCurve w₀ hw₀)
    -- framed points over an extension
    {E : BundlesOfType X (groupMap r) V₁} (m : E₁ ⟶ E) (θ : E.right.algebra ≅ Q.algebra)
    (hθ : m.right.map ≫ θ.hom = g ≫ e) {J : Type u} [Fintype J] {F : J → FramedPoint E.right}
    (hF : AreApart fun i => (F i).point) {n : J → ℕ}
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map (e ≫ θ.inv).op)).HasZeros
      fun i : Σ i, Fin (n i) => (F i.1).point)
    (hs : ∀ i, (F i).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _)
      (s.pullback (X ◁ (algSpec (.of k)).map (e ≫ θ.inv).op)) (n i)) :
    ∃ (K : J → FramedPoint Q) (u : J → LoopGroup k H Q.algebra),
      (∀ j, (K j).point = testHom θ.hom ≫ (F j).point) ∧
      (∀ j, ∀ a ∈ P.radical, (u j).val.ofConv a = 0) ∧
      HasLoops γ K (fun j => (DiscChange.ofUnit γ.map 1).loops H
        ((constantLoop k H Q.algebra (P.loopPoint (n j • (ν₁ - ν₀))))⁻¹ * u j)) ∧
      ((∀ j, u j ∈ (ArcGroup.toLoopGroup k H Q.algebra).range) →
        ∃ m : Y ⟶ Z₀, m.right.map ≫ w₀.map = p.base ≫ w.map ≫ γ.map ∧ q.baseChange m = p₀) := by
  let ω : Z.right.algebra ≅ Q.algebra := @asIso _ _ _ _ w.map ‹IsIso w.map›
  let ω₀ : Z₀.right.algebra ≅ Q₀.algebra := @asIso _ _ _ _ w₀.map ‹IsIso w₀.map›
  let γ' : Q.algebra ⟶ Q₀.algebra := γ.map
  have hγ' : e ≫ γ' = e₀ := γ.base_map
  have hθ₀ : m.right.map ≫ θ.hom ≫ γ' = g ≫ e₀ := by
    rw [reassoc_of% hθ, hγ']
  have hm₁ := comp_comp_inv_eq_of_comp hθ (ω := ω) hw h₁
  obtain ⟨P₁, ⟨hP₁, hP₁'⟩, -⟩ := p₁.existsUnique_precomp m hm₁
  obtain ⟨P₀, ⟨hP₀, hP₀'⟩, -⟩ := p₀.existsUnique_precomp m
    (comp_comp_inv_eq_of_comp hθ₀ (ω := ω₀) hw₀ h₀)
  have hb : q.base ≫ p.base = p₁.base := congrArg TypePush.Push.base hp
  obtain ⟨q', ⟨hq', hq''⟩, -⟩ := q.existsUnique_precomp m (φ := (θ.hom ≫ ω.inv) ≫ inv p.base) (by
    rw [← Category.assoc, hm₁, ← hb, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  have hpq : p.trans h q' = P₁ := by
    refine (p₁.existsUnique_precomp m hm₁).unique ⟨?_, ?_⟩ ⟨hP₁, hP₁'⟩
    · refine (congrArg (· ≫ p.base) hq').trans ?_
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · rw [← TypePush.Push.trans_precomp, hq'', hp]
  subst hP₁' hP₀'
  -- the arrows to the bundles over the extension
  let f : S ⟶ V₁.algebra := r₀.base ≫ inv t₀.base
  have hf₀ : f ≫ t₀.base = r₀.base := by simp [f]
  have hf₁ : f ≫ (t.trans h' t₀ l hl).base = r₁.base :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.base) hf₀).trans
      (comp_eq_of_triangles hg₀ hg₁))
  have hθ' : g ≫ e ≫ θ.inv = m.right.map := by
    rw [← Category.assoc, ← hθ, Category.assoc, θ.hom_inv_id, Category.comp_id]
  have hf : f ≫ E.hom.map = e ≫ θ.inv := by
    rw [← congrArg BunPoint.Hom.map (StructuredArrow.w m)]
    exact comp_inv_comp_comp hg₀ hθ'
  have hγ₁ : (P₁.partArrow r₁ P.borelInclusion hf₁ ≫ restrictionMap s.partToCurve w hw) ≫ γ =
      P₀.partArrow r₀ P.borelInclusion hf₀ ≫ restrictionMap s.partToCurve w₀ hw₀ := by
    have hf' : g ≫ f ≫ E.hom.map = ((inducedFunctor X P.borelInclusion).map m.right).map :=
      (congrArg (g ≫ ·) hf).trans hθ'
    have e₁ := P₁.comp_partArrow P.borelInclusion r₁ m hf₁ hf' h₁
    have e₀ := P₀.comp_partArrow P.borelInclusion r₀ m hf₀ hf' h₀
    have e₂ : (P₁.base ≫ ω.hom) ≫ γ' = P₀.base ≫ ω₀.hom := by
      rw [hP₁, hP₀]
      simp
    refine ((partialBundles s.partToBase (hopfGroup k H)).existsUnique_hom_of_fac
      (s.partBundleMap ((inducedFunctor X P.borelInclusion).map m.right) hf') _ _ rfl).unique
        ⟨e₂, ?_⟩ ⟨rfl, rfl⟩
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ γ) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) e₁))).trans (hγ.trans ?_))
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₀)).symm
  have : IsIso (t.trans h' t₀ l hl).base := inferInstanceAs (IsIso (t₀.base ≫ t.base))
  obtain ⟨hz₁, hs₁⟩ := r₁.hasZeros_and_hasOrder (H := H ⧸ P.borel) hg₁ m hθ' hz hs
  obtain ⟨hz₀, hs₀⟩ := r₀.hasZeros_and_hasOrder (H := H ⧸ P.borel) hg₀ m hθ' hz hs
  obtain ⟨K, u, hK, hu, hl, hu'⟩ := exists_hasLoops_of_pushes hev htor hr hc₁' hc₀' hc₀ hcν₁ hcν₀
    r₁ r₀ hH p q' h hpq P₀ F hF hz₁ hs₁ hz₀ hs₀ hf₁ hf₀ hγ₁
  have e₃ : P₁.base ≫ ω.hom = θ.hom := by
    rw [hP₁, Category.assoc, ω.inv_hom_id, Category.comp_id]
  refine ⟨K, u, fun j => (hK j).trans (congrArg (fun f => testHom f ≫ (F j).point) e₃), hu, hl,
    fun h => ?_⟩
  · obtain ⟨m', hm', hm''⟩ := hu' h
    exact ⟨m', hm', by rw [← hq'', TypePush.Push.baseChange_precomp, hm'']⟩

end SatakeTheory.MainEquivalence

end
