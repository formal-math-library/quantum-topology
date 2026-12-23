import Canon.Lemmas.DerivedGeometry.SmoothDescent.NerveModules
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.BaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PullbackValues

/-!
# Values of couniversal arrows

Let `θ : f^* N ⟶ W` be couniversal for the pullback along a map `f : X ⟶ Y` of prestacks, so that
`N` is the pushforward of `W`.  At a dg point of `Y` over which the fibre of `f` is affine, the
value of `N` is that of `W` at the initial point of the fibre.

## Main definitions and results

* `MainEquivalence.valuesOver`: a map out of the pullback of a sheaf, on values.
* `MainEquivalence.nerveValuesOver`: the same along diagrams of dg points.
* `MainEquivalence.sectionImage`: the same map, on sections of pullbacks.
* `MainEquivalence.bijective_nerveValuesOver`: couniversal arrows, over affine fibres.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
  SatakeTheory SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y X' Y' : Prestack k}

/-- The values of a pullback. -/
theorem sheafValues_obj_pullback (f : X ⟶ Y) (N : StableHomotopy (isStableCategory_qcoh Y)) :
    (sheafValues X).obj ((hoPull f).obj N) =
      mapHomotopyCategory ((truncation 2).map (dgPointsMap f)) ⋙ sheafPointHomology N.as.as :=
  (congrArg sheafPointHomology (show ((hoPull f).obj N).as.as =
    (underlyingPullback f).app _ N.as.as from rfl)).trans (sheafPointHomology_pullback f N.as.as)

variable {f : X ⟶ Y} {N : StableHomotopy (isStableCategory_qcoh Y)}
  {W : StableHomotopy (isStableCategory_qcoh X)}

variable (θ : (hoPull f).obj N ⟶ W)

/-- A map out of the pullback of a sheaf, on values. -/
def valuesOver :
    mapHomotopyCategory ((truncation 2).map (dgPointsMap f)) ⋙ sheafPointHomology N.as.as ⟶
      sheafPointHomology W.as.as :=
  eqToHom (sheafValues_obj_pullback f N).symm ≫ (sheafValues X).map θ

/-- The value of a section of a pullback, written out. -/
theorem pullbackValue_apply (g : X ⟶ Y) (N : StableHomotopy (isStableCategory_qcoh Y))
    {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : (dgPointsMap g).app (op ⦋0⦌) x = y) (t : unitObject X ⟶ (hoPull g).obj N) :
    (eqToHom (sheafValue_pullback_eq g N e)).map (sectionValue _ x t) = pullbackValue g N e t :=
  ((DFunLike.congr_fun (pullbackValue.eq_1 g N e) t).trans (AddMonoidHom.comp_apply _ _ t)).symm

omit [CharZero k] in
/-- Maps of diagrams of modules, after an identification of their sources. -/
theorem app_map_heq {C : Type*} [Category* C] {P Q R R' : C ⥤ RingModule k} {ψ : Q ⟶ R'}
    {φ : P ⟶ R} (h : Q = P) (hR : R' = R) (hψ : ψ ≍ eqToHom h ≫ φ) {c : C} (e : P.obj c = Q.obj c)
    {m : (P.obj c).module} {m' : (Q.obj c).module} (hm : (eqToHom e).map m = m') :
    (ψ.app c).map m' ≍ (φ.app c).map m := by
  subst h hR hm
  obtain rfl := eq_of_heq hψ
  rw [eqToHom_refl, Category.id_comp]
  rfl

omit [CharZero k] in
/-- Equal maps of modules, with other names for the elements. -/
theorem map_eq_of_arrowMk {M N M' N' : RingModule k} {f : M ⟶ N} {f' : M' ⟶ N'}
    (h : Arrow.mk f = Arrow.mk f') (e : M' = M) (e' : N' = N) {m' : M'.module} {m : M.module}
    (hm : (eqToHom e).map m' = m) {n' : N'.module} (hn : f'.map m' = n') {n : N.module}
    (hn' : (eqToHom e').map n' = n) : f.map m = n := by
  subst e e' hm hn hn'
  rw [Arrow.mk_injective _ _ h]
  rfl

/-- The value of the image of a section of the pullback. -/
theorem valuesOver_pullbackValue {a : X' ⟶ X} (x : (dgPoints X' : SSet.{u + 1}) _⦋0⦌)
    (t : unitObject X' ⟶ (hoPull a).obj ((hoPull f).obj N))
    {m : (sheafValue N ((dgPointsMap f).app (op ⦋0⦌) ((dgPointsMap a).app (op ⦋0⦌) x))).module}
    (hm : (eqToHom (sheafValue_pullback f N _)).map (pullbackValue a _ rfl t) = m) :
    ((valuesOver θ).app (HomotopyCategory.mk ((dgPointsMap a).app (op ⦋0⦌) x))).map m =
      pullbackValue a W rfl (t ≫ (hoPull a).map θ) :=
  (eq_of_heq (app_map_heq (ψ := valuesOver θ) (φ := (sheafValues X).map θ)
      (sheafValues_obj_pullback f N).symm rfl (heq_of_eq (valuesOver.eq_1 θ))
      (c := HomotopyCategory.mk ((dgPointsMap a).app (op ⦋0⦌) x)) (sheafValue_pullback f N _)
      hm)).trans
    (map_eq_of_arrowMk
      (f := ((sheafValues X).map θ).app (HomotopyCategory.mk ((dgPointsMap a).app (op ⦋0⦌) x)))
      (f' := ((sheafValues X').map ((hoPull a).map θ)).app (HomotopyCategory.mk x))
      (congrArg (fun F => Arrow.mk (F.map θ)) (sheafValues_pullback a x))
      (sheafValue_pullback_eq a _ rfl) (sheafValue_pullback_eq a W rfl)
      (pullbackValue_apply a _ rfl t) (sheafValues_map_sectionValue _ t ((hoPull a).map θ))
      (pullbackValue_apply a W rfl _))

omit [CharZero k] in
/-- Identifications of modules over algebras compose. -/
theorem eqToHom_map_trans {M M' M'' : RingModule k} (p : M = M') (q : M' = M'') {m : M.module}
    {m' : M'.module} (hm : (eqToHom p).map m = m') :
    (eqToHom q).map m' = (eqToHom (p.trans q)).map m := by
  subst p q hm
  rfl

/-- Values of a section, along two identifications of its sheaf. -/
theorem sectionValue_congr {K K₁ K₂ : StableHomotopy (isStableCategory_qcoh X')}
    {x : (dgPoints X' : SSet.{u + 1}) _⦋0⦌} {A : RingModule k} (p : K = K₁)
    {q : K ⟶ K₂} (hq : ∃ h, q = eqToHom h) (a₁ : sheafValue K₁ x = A) (a₂ : sheafValue K₂ x = A)
    (t : unitObject X' ⟶ K) :
    (eqToHom a₁).map (sectionValue K₁ x (t ≫ eqToHom p)) =
      (eqToHom a₂).map (sectionValue K₂ x (t ≫ q)) := by
  obtain ⟨h, rfl⟩ := hq
  subst p h
  rfl

/-- The value of a section of an iterated pullback is that of the section of the pullback along the
composite. -/
theorem pullbackValue_comp_eqToHom {a : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (hq : (hoPull f').obj ((hoPull g).obj N) = (hoPull a).obj ((hoPull f).obj N))
    {x : (dgPoints X' : SSet.{u + 1}) _⦋0⦌}
    (h' : (dgPointsMap (f' ≫ g)).app (op ⦋0⦌) x =
      (dgPointsMap f).app (op ⦋0⦌) ((dgPointsMap a).app (op ⦋0⦌) x))
    (t : unitObject X' ⟶ (hoPull f').obj ((hoPull g).obj N)) :
    (eqToHom (sheafValue_pullback f N _)).map (pullbackValue a ((hoPull f).obj N) rfl
        (t ≫ eqToHom hq)) =
      pullbackValue (f' ≫ g) N h' (t ≫ (hoPullComp (Eq.refl (f' ≫ g))).hom.app N) :=
  (eqToHom_map_trans _ (sheafValue_pullback f N _) (pullbackValue_apply a _ rfl _)).trans
    ((sectionValue_congr hq (exists_eqToHom_of_app (exists_hoPullComp_app (Eq.refl (f' ≫ g)) N)) _
      (sheafValue_pullback_eq (f' ≫ g) N h') t).trans (pullbackValue_apply (f' ≫ g) N h' _))

section Squares

variable {g : Y' ⟶ Y} {a : X' ⟶ X} {f' : X' ⟶ Y'} (w : a ≫ f = f' ≫ g)

include w in
/-- The pullbacks of a sheaf along the two ways through a square. -/
theorem hoPull_square (N : StableHomotopy (isStableCategory_qcoh Y)) :
    (hoPull f').obj ((hoPull g).obj N) = (hoPull a).obj ((hoPull f).obj N) :=
  Functor.congr_obj (sheafPullback_square w).symm N

/-- A map out of the pullback of a sheaf along `f`, as a map from sections over `Y'` to sections
over the fibre product `X'`. -/
def sectionImage (φ : unitObject Y' ⟶ (hoPull g).obj N) : unitObject X' ⟶ (hoPull a).obj W :=
  (pullSection f' φ ≫ eqToHom (hoPull_square w N)) ≫ (hoPull a).map θ

/-- **Values of images of sections**, along an edge to the image of a dg point of the fibre
product. -/
theorem pullbackValue_sectionImage {y : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
    {x : (dgPoints X' : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge y ((dgPointsMap f').app (op ⦋0⦌) x))
    {b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hb : (dgPointsMap g).app (op ⦋0⦌) y = b)
    {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hz : (dgPointsMap a).app (op ⦋0⦌) x = z)
    (e : SSet.Edge b ((dgPointsMap f).app (op ⦋0⦌) z))
    (he : (dgPointsMap g).app (op ⦋1⦌) E.edge = e.edge) (φ : unitObject Y' ⟶ (hoPull g).obj N) :
    pullbackValue a W hz (sectionImage θ w φ) = ((valuesOver θ).app (HomotopyCategory.mk z)).map
      ((sheafValueMap N e).map (pullbackValue g N hb φ)) := by
  subst hb hz
  have h : (dgPointsMap g).app (op ⦋0⦌) ((dgPointsMap f').app (op ⦋0⦌) x) =
      (dgPointsMap f).app (op ⦋0⦌) ((dgPointsMap a).app (op ⦋0⦌) x) := by
    have h := congrArg (fun φ => (dgPointsMap φ).app (op ⦋0⦌) x) w
    rw [dgPointsMap_comp, dgPointsMap_comp] at h
    exact h.symm
  have h' := (congrArg (fun F => F.app (op ⦋0⦌) x) (dgPointsMap_comp f' g)).trans h
  rw [sectionImage]
  exact (valuesOver_pullbackValue θ x _ ((pullbackValue_comp_eqToHom (hoPull_square w N) h' _).trans
    ((pullbackValue_pullSection g (Eq.refl _) (Eq.refl (f' ≫ g)) h' E h φ).trans
      (congrArg (fun e => (sheafValueMap N e).map (pullbackValue g N (Eq.refl _) φ))
        (Edge.ext he))))).symm

/-- **Couniversal arrows on sections**: sections over `Y'` are sections over the fibre product. -/
theorem bijective_sectionImage (hP : HasPointwisePushforward f)
    (hg : leftFibrations (dgPointsMap g))
    (hsq : IsPullback (dgPointsMap a) (dgPointsMap f') (dgPointsMap f) (dgPointsMap g))
    (hθ : ∀ M, Function.Bijective fun φ : M ⟶ N => (hoPull f).map φ ≫ θ) :
    Function.Bijective (sectionImage θ w) := by
  have := quasicategory_dgAlgebra k
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((eqToIso (hoPull_obj_unitObject f')).homFromEquiv.bijective.comp
      (LanglandsTheory.bijective_push_of_couniversal hP hg hsq w θ hθ (unitObject Y')))
  exact ((Category.assoc (pullSection f' φ) _ _).trans
    (Category.assoc (eqToHom (hoPull_obj_unitObject f').symm) ((hoPull f').map φ) _)).symm

end Squares

section Diagrams

omit [CharZero k] in
/-- Equal composites, followed by a functor. -/
theorem comp_comp_eq {A B C C' C'' D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* C'] [Category* C''] [Category* D] [Category* E] {t : A ⥤ B} {n : B ⥤ C} {m : C ⥤ D}
    {n' : A ⥤ C'} {m' : C' ⥤ C''} {d : C'' ⥤ D} (h : n' ⋙ m' ⋙ d = t ⋙ n ⋙ m) (p : D ⥤ E) :
    t ⋙ n ⋙ m ⋙ p = (n' ⋙ m') ⋙ d ⋙ p :=
  (congrArg (· ⋙ p) h).symm

omit [CharZero k] in
/-- Values of a transformation after an identification and a functor. -/
theorem app_map_heq_of_heq_whiskerLeft {A B : Type*} [Category* A] [Category* B]
    {F H : A ⥤ RingModule k} {L : A ⥤ B} {G G' : B ⥤ RingModule k} {φ : F ⟶ H} (h : F = L ⋙ G)
    (h' : H = L ⋙ G') (β : G ⟶ G') (hφ : φ ≍ eqToHom h ≫ Functor.whiskerLeft L β) {p : A} {q : B}
    (hq : L.obj p = q) (e : F.obj p = G.obj q) {n : (F.obj p).module} {m : (G.obj q).module}
    (hm : (eqToHom e).map n = m) : (φ.app p).map n ≍ (β.app q).map m := by
  subst h h' hq hm
  obtain rfl := eq_of_heq hφ
  rw [eqToHom_refl, Category.id_comp]
  rfl

variable {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J'] {T : J' ⥤ J}
  {s : nerve J ⟶ (dgPoints Y : SSet.{u + 1})} {σ : nerve J' ⟶ (dgPoints X : SSet.{u + 1})}

/-- The values of a pullback along a diagram of dg points. -/
theorem nerveModules_comp (hσ : σ ≫ dgPointsMap f = nerveMap T ≫ s)
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    T ⋙ nerveModules F s = (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map σ)) ⋙
      mapHomotopyCategory ((truncation 2).map (dgPointsMap f)) ⋙ sheafPointHomology F := by
  have h₁ : mapHomotopyCategory ((truncation 2).map (σ ≫ dgPointsMap f)) =
      mapHomotopyCategory ((truncation 2).map σ) ⋙
        mapHomotopyCategory ((truncation 2).map (dgPointsMap f)) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have h₂ : mapHomotopyCategory ((truncation 2).map (nerveMap T ≫ s)) =
      mapHomotopyCategory ((truncation 2).map (nerveMap T)) ⋙
        mapHomotopyCategory ((truncation 2).map s) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have h₃ := congrArg (fun F => nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map F)) hσ
  have h₄ : nerveToHo ⋙ (mapHomotopyCategory ((truncation 2).map σ) ⋙
      mapHomotopyCategory ((truncation 2).map (dgPointsMap f))) =
        T ⋙ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map s) := by
    rw [← h₁, h₃.trans (congrArg (nerveToHo ⋙ ·) h₂)]
    exact congrArg (· ⋙ mapHomotopyCategory ((truncation 2).map s)) (nerveToHo_comp_nerveMap T)
  exact comp_comp_eq h₄ (sheafPointHomology F)

/-- A map out of the pullback of a sheaf, on values along diagrams of dg points. -/
def nerveValuesOver (θ : (hoPull f).obj N ⟶ W) (hσ : σ ≫ dgPointsMap f = nerveMap T ≫ s) :
    T ⋙ nerveModules N.as.as s ⟶ nerveModules W.as.as σ :=
  eqToHom (nerveModules_comp hσ N.as.as) ≫
    Functor.whiskerLeft (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map σ)) (valuesOver θ)

/-- The values at an object of the diagram. -/
theorem nerveValuesOver_app (θ : (hoPull f).obj N ⟶ W) (hσ : σ ≫ dgPointsMap f = nerveMap T ≫ s)
    (p : J') (h : sheafValue N (s.app (op ⦋0⦌) (nerveEquiv.symm (T.obj p))) =
      sheafValue N ((dgPointsMap f).app (op ⦋0⦌) (σ.app (op ⦋0⦌) (nerveEquiv.symm p))))
    {n : (sheafValue N (s.app (op ⦋0⦌) (nerveEquiv.symm (T.obj p)))).module}
    {m : (sheafValue N ((dgPointsMap f).app (op ⦋0⦌)
      (σ.app (op ⦋0⦌) (nerveEquiv.symm p)))).module} (hm : (eqToHom h).map n = m) :
    ((nerveValuesOver θ hσ).app p).map n = ((valuesOver θ).app
      (HomotopyCategory.mk (σ.app (op ⦋0⦌) (nerveEquiv.symm p)))).map m :=
  eq_of_heq (app_map_heq_of_heq_whiskerLeft (nerveModules_comp hσ N.as.as) rfl (valuesOver θ)
    (heq_of_eq (nerveValuesOver.eq_1 θ hσ)) (p := p)
    (q := HomotopyCategory.mk (σ.app (op ⦋0⦌) (nerveEquiv.symm p))) rfl h hm)

omit [CharZero k] in
/-- Values of a transformation after a map. -/
theorem comp_map_apply {F : J ⥤ RingModule k} {G : J' ⥤ RingModule k} (β : T ⋙ F ⟶ G) {i : J}
    {p : J'} (v : i ⟶ T.obj p) (n : (F.obj i).module) :
    ((β.app p).map.comp (F.map v).map : (F.obj i).module →+ (G.obj p).module) n =
      (β.app p).map ((F.map v).map n) :=
  rfl

/-- The same at `p`, after a map to the image of `p`. -/
def valueAlong (θ : (hoPull f).obj N ⟶ W) (hσ : σ ≫ dgPointsMap f = nerveMap T ≫ s) {i : J} {p : J'}
    (v : i ⟶ T.obj p) : ((nerveModules N.as.as s).obj i).module →+
      ((nerveModules W.as.as σ).obj p).module :=
  ((nerveValuesOver θ hσ).app p).map.comp ((nerveModules N.as.as s).map v).map

theorem valueAlong_apply (θ : (hoPull f).obj N ⟶ W) (hσ : σ ≫ dgPointsMap f = nerveMap T ≫ s)
    {i : J} {p : J'} (v : i ⟶ T.obj p) (n : ((nerveModules N.as.as s).obj i).module) :
    valueAlong θ hσ v n =
      ((nerveValuesOver θ hσ).app p).map (((nerveModules N.as.as s).map v).map n) :=
  (DFunLike.congr_fun (valueAlong.eq_1 θ hσ v) n).trans (comp_map_apply (nerveValuesOver θ hσ) v n)

/-- The map of values along an edge with another name for its target. -/
theorem sheafValueMap_ofEq {v v' v'' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v v')
    (h : v' = v'') {n : (sheafValue N v).module} {m : (sheafValue N v').module}
    (hm : (sheafValueMap N E).map n = m) :
    (eqToHom (congrArg (sheafValue N) h)).map m = (sheafValueMap N (E.ofEq rfl h)).map n := by
  subst h hm
  rfl

variable {g : Y' ⟶ Y} {a : X' ⟶ X} {f' : X' ⟶ Y'} (w : a ≫ f = f' ≫ g)
  {y : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} {x : (dgPoints X' : SSet.{u + 1}) _⦋0⦌}
  (E : SSet.Edge y ((dgPointsMap f').app (op ⦋0⦌) x)) (hσ : σ ≫ dgPointsMap f = nerveMap T ≫ s)
  {i : J} {p : J'} (v : i ⟶ T.obj p)
  (hb : (dgPointsMap g).app (op ⦋0⦌) y = s.app (op ⦋0⦌) (nerveEquiv.symm i))
  (hz : (dgPointsMap a).app (op ⦋0⦌) x = σ.app (op ⦋0⦌) (nerveEquiv.symm p))
  (he : (dgPointsMap g).app (op ⦋1⦌) E.edge = s.app (op ⦋1⦌) (nerve.edgeMk v).edge)

include w hb hz he

/-- **Values of images of sections** along diagrams of dg points. -/
theorem pullbackValue_sectionImage_valueAlong (θ : (hoPull f).obj N ⟶ W)
    (φ : unitObject Y' ⟶ (hoPull g).obj N) :
    pullbackValue a W hz (sectionImage θ w φ) = valueAlong θ hσ v (pullbackValue g N hb φ) := by
  have h₀ : nerveEquiv.symm (T.obj p) = (nerveMap T).app (op ⦋0⦌) (nerveEquiv.symm p) :=
    ComposableArrows.ext₀ rfl
  have h : s.app (op ⦋0⦌) (nerveEquiv.symm (T.obj p)) =
      (dgPointsMap f).app (op ⦋0⦌) (σ.app (op ⦋0⦌) (nerveEquiv.symm p)) :=
    (congrArg (s.app (op ⦋0⦌)) h₀).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌)) (nerveEquiv.symm p)).symm
  refine (pullbackValue_sectionImage θ w E hb hz (((nerve.edgeMk v).map s).ofEq rfl h) he φ).trans ?_
  exact ((valueAlong_apply θ hσ v _).trans (nerveValuesOver_app θ hσ p (congrArg (sheafValue N) h)
    (sheafValueMap_ofEq ((nerve.edgeMk v).map s) h rfl))).symm

/-- **Couniversal arrows along diagrams of dg points**: the source of the arrow over an object with
affine fibre, along a map to the image of the initial point of the fibre. -/
theorem bijective_nerveValuesOver (θ : (hoPull f).obj N ⟶ W) (hP : HasPointwisePushforward f)
    (hg : leftFibrations (dgPointsMap g))
    (hsq : IsPullback (dgPointsMap a) (dgPointsMap f') (dgPointsMap f) (dgPointsMap g))
    (hθ : ∀ M, Function.Bijective fun φ : M ⟶ N => (hoPull f).map φ ≫ θ)
    (hy : IsStronglyInitial y) (hx : IsStronglyInitial x) :
    Function.Bijective (valueAlong θ hσ v) :=
  (Function.Bijective.of_comp_iff _ (bijective_pullbackValue g N hb hy)).1
    ((congrArg Function.Bijective (funext fun φ =>
      pullbackValue_sectionImage_valueAlong w E hσ v hb hz he θ φ)).mp
        ((bijective_pullbackValue a W hz hx).comp (bijective_sectionImage θ w hP hg hsq hθ)))

end Diagrams

end MainEquivalence

end
