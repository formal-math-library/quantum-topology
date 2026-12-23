import Canon.Lemmas.WebsterWilliamson.GaloisDescent.AffineImage

/-!
# The inverse image of systems of sheaves over the base field

A projective system of sheaves on the schemes over a quotient stack over a finite field `k` has an
inverse image, a Weil sheaf. This is left adjoint to the functor of the sections that the Frobenius
automorphism fixes.

## Main definitions

* `WebsterWilliamson.QuotientStack.chartImage F K`: the inverse image, as a presheaf.
* `WebsterWilliamson.QuotientStack.toWeilSheaf S F R`: the functor of the inverse image.
* `WebsterWilliamson.QuotientStack.toWeilSheafAdjunction S F R`
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

variable (S F) in
/-- The level of a chart. -/
@[simps]
def Chart.levels : Chart S F ⥤ ℕ where
  obj P := P.level
  map f := homOfLE f.level_le

variable (F) in
/-- The inverse image of a system of presheaves over `k`. -/
def chartImage (K : ℕᵒᵖ ⥤ (LisseEtale S k)ᵒᵖ ⥤ ModuleCat.{0} R) :
    (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R :=
  Functor.prod' (Chart.levels S F).op (Chart.toAffine S F).op ⋙
    Functor.uncurry.obj (K ⋙ affineImage S R)

namespace chartImage

variable {K : ℕᵒᵖ ⥤ (LisseEtale S k)ᵒᵖ ⥤ ModuleCat.{0} R} {P Q : Chart S F} {q r : LisseEtale S k}
  {m n : ℕ}

/-- The inverse image of a section. -/
def mk (K : ℕᵒᵖ ⥤ (LisseEtale S k)ᵒᵖ ⥤ ModuleCat.{0} R)
    (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q) (h : P.level ≤ m) :
    (K.obj (op m)).obj (op q) →ₗ[R] (chartImage F K).obj (op P) :=
  affineImage.mk (K.obj (op P.level)) a ∘ₗ ((K.map (homOfLE h).op).app (op q)).hom

theorem map_mk (f : Q ⟶ P) (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q)
    (h : P.level ≤ m) (s : (K.obj (op m)).obj (op q)) : (chartImage F K).map f.op (mk K a h s) =
      mk K ((Chart.toAffine S F).map f ≫ a) (f.level_le.trans h) s := by
  refine (congrArg (((affineImage S R).obj (K.obj (op Q.level))).map
    ((Chart.toAffine S F).map f).op) (affineImage.app_mk (K.map (homOfLE f.level_le).op) a _)).trans
      ((affineImage.map_mk _ _ _).trans ?_)
  exact congrArg (affineImage.mk (K.obj (op Q.level)) ((Chart.toAffine S F).map f ≫ a))
    congr(($(K.map_comp (homOfLE h).op (homOfLE f.level_le).op)).app (op q) s).symm

theorem mk_map (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q) (h : P.level ≤ m)
    (e : q ⟶ r) (s : (K.obj (op m)).obj (op r)) :
    mk K a h ((K.obj (op m)).map e.op s) = mk K (a ≫ (toAffine S k).map e) h s := by
  refine Eq.trans ?_ (affineImage.mk_map a e _)
  exact congrArg (affineImage.mk _ a) congr($((K.map (homOfLE h).op).naturality e.op) s)

theorem mk_app (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q) (h : P.level ≤ m)
    (h' : m ≤ n) (s : (K.obj (op n)).obj (op q)) :
    mk K a h ((K.map (homOfLE h').op).app (op q) s) = mk K a (h.trans h') s :=
  congrArg (affineImage.mk _ a)
    congr(($(K.map_comp (homOfLE h').op (homOfLE h).op)).app (op q) s).symm

theorem mk_le_rfl (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q)
    (s : (K.obj (op P.level)).obj (op q)) :
    mk K a le_rfl s = affineImage.mk (K.obj (op P.level)) a s :=
  congrArg (affineImage.mk _ a) congr(($(K.map_id (op P.level))).app (op q) s)

theorem obj_ext {N : ModuleCat.{0} R} {φ ψ : (chartImage F K).obj (op P) ⟶ N}
    (h : ∀ (q : LisseEtale S k) (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q)
      (s : (K.obj (op P.level)).obj (op q)), φ (mk K a le_rfl s) = ψ (mk K a le_rfl s)) : φ = ψ :=
  affineImage.hom_ext fun q a s ↦ mk_le_rfl a s ▸ h q a s

/-- Every section of the inverse image comes from a model. -/
theorem exists_mk_eq [S.IsAlgebraic] (hm : P.level = m) (x : (chartImage F K).obj (op P)) :
    ∃ (M : P.Model) (s : (K.obj (op m)).obj (op M.scheme)), mk K M.hom hm.le s = x := by
  subst hm
  obtain ⟨M, s, h⟩ := affineImage.exists_mk_eq (G := K.obj (op P.level)) x
  exact ⟨M, s, (mk_le_rfl M.hom s).trans h⟩

/-- If the inverse image of a section is zero, the section is zero on a model. -/
theorem exists_map_eq_zero [S.IsAlgebraic] (hm : P.level = m)
    {a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q} {s : (K.obj (op m)).obj (op q)}
    (hs : mk K a hm.le s = 0) : ∃ (M : P.Model) (e : M.scheme ⟶ q),
      M.hom ≫ (toAffine S k).map e = a ∧ (K.obj (op m)).map e.op s = 0 := by
  subst hm
  exact affineImage.exists_map_eq_zero ((mk_le_rfl a s).symm.trans hs)

variable {W : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R} (g : chartImage F K ⟶ W)

/-- A map from the inverse image has fixed values at the inverse images of sections. -/
def fix (m : ℕ) (q : LisseEtale S k) : (K.obj (op m)).obj (op q) →ₗ[R] invariants W m q :=
  LinearMap.codRestrict _
    ((g.app (op (q.extend F m))).hom ∘ₗ mk K (extendProj m q) (level_extend_le F m q)) fun s i ↦ by
      refine (congr($(g.naturality (extendFrobenius F m q i).op)
        (mk K (extendProj m q) (level_extend_le F m q) s))).symm.trans
          (congrArg (g.app (op (q.extend F m))) ((map_mk _ _ _ s).trans ?_))
      congr 2
      exact extendFrobenius_comp_proj ..

theorem pull_fix (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q) (h : P.level ≤ m)
    (s : (K.obj (op m)).obj (op q)) :
    invariants.pull a h (fix g m q s) = g.app (op P) (mk K a h s) := by
  refine (congr($(g.naturality (extendHom a 0 h).op)
    (mk K (extendProj m q) (level_extend_le F m q) s))).symm.trans
      (congrArg (g.app (op P)) ((map_mk _ _ _ s).trans ?_))
  congr 2
  exact extendHom_comp_proj ..

end chartImage

open chartImage invariants Charts

section

variable [S.IsAlgebraic] {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)}
  {W : WeilSheaf S F R}

/-- A map from the inverse image gives a map to the fixed sections. -/
def toFixedSections (g : chartImage F (K ⋙ sheafToPresheaf _ _) ⟶ W.obj) :
    K ⟶ (fixedSections S F R).obj W where
  app m := ⟨
    { app q := ModuleCat.ofHom (fix g m.unop q.unop)
      naturality q r e := ModuleCat.hom_ext (LinearMap.ext fun s ↦ ext_of_pull
        (s := fix g m.unop r.unop ((K.obj m).obj.map e s))
        (t := invariants.map W.obj e.unop (le_refl _) (fix g m.unop q.unop s)) (by
          rw [pull_map, pull_fix, pull_fix]
          exact congrArg (g.app _) (mk_map (K := K ⋙ sheafToPresheaf _ _) _ _ e.unop s))) }⟩
  naturality m n h := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ext_of_pull
      (s := fix g n.unop q.unop ((K.map h).hom.app q s))
      (t := invariants.map W.obj (𝟙 q.unop) h.unop.le (fix g m.unop q.unop s)) (by
        rw [pull_map, pull_fix, pull_fix, CategoryTheory.Functor.map_id, Category.comp_id]
        exact congrArg (g.app _) (mk_app (K := K ⋙ sheafToPresheaf _ _) _ _ h.unop.le s)))))

theorem bijective_toFixedSections : Function.Bijective (toFixedSections (K := K) (W := W)) := by
  refine ⟨fun g g' h ↦ NatTrans.ext (funext fun P ↦ obj_ext fun q a s ↦ ?_), fun φ ↦ ?_⟩
  · rw [← pull_fix, ← pull_fix]
    exact congr(pull a le_rfl ((($h).app (op P.unop.level)).hom.app (op q) s))
  · let φ' (m : ℕ) (q : LisseEtale S k) :
        (K.obj (op m)).obj.obj (op q) →ₗ[R] invariants W.obj m q :=
      ((φ.app (op m)).hom.app (op q)).hom
    have h₁ (m : ℕ) (q r : LisseEtale S k) (e : q ⟶ r) (s : (K.obj (op m)).obj.obj (op r)) :
        φ' m q ((K.obj (op m)).obj.map e.op s) =
          invariants.map W.obj e (le_refl m) (φ' m r s) :=
      congr($((φ.app (op m)).hom.naturality e.op) s)
    have h₂ (m n : ℕ) (h : m ≤ n) (q : LisseEtale S k) (s : (K.obj (op n)).obj.obj (op q)) :
        φ' m q ((K.map (homOfLE h).op).hom.app (op q) s) =
          invariants.map W.obj (𝟙 q) h (φ' n q s) :=
      congr((($(φ.naturality (homOfLE h).op)).hom.app (op q)) s)
    have key (P : Chart S F) := affineImage.exists_hom (X := (Chart.toAffine S F).obj P)
      (G := (K.obj (op P.level)).obj) (N := W.obj.obj (op P))
      (fun q a ↦ pull a le_rfl ∘ₗ φ' P.level q) fun q r a e s ↦
        (congrArg (pull a le_rfl) (h₁ _ _ _ e s)).trans (pull_map _ _ _ _ _)
    choose g hg using key
    have hg' {P : Chart S F} {q : LisseEtale S k} {m : ℕ} (h : P.level ≤ m)
        (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q)
        (s : (K.obj (op m)).obj.obj (op q)) :
        g P (chartImage.mk (K ⋙ sheafToPresheaf _ _) a h s) = pull a h (φ' m q s) := by
      refine (hg P q a _).trans ((congrArg (pull a le_rfl) (h₂ _ _ h q s)).trans ?_)
      rw [pull_map, CategoryTheory.Functor.map_id, Category.comp_id]
    refine ⟨{ app P := g P.unop, naturality P Q f := ?_ }, ?_⟩
    · refine obj_ext fun q a s ↦ ?_
      refine (congrArg (g Q.unop) (map_mk f.unop a le_rfl s)).trans ?_
      refine (hg' _ _ s).trans (((congrArg (W.obj.map f) (hg' le_rfl a s)).trans ?_).symm)
      exact map_pull f.unop a le_rfl _
    · refine NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦
        ModuleCat.hom_ext (LinearMap.ext fun s ↦ ext_of_pull (t := φ' m.unop q.unop s) ?_))))
      exact (pull_fix ..).trans (hg' _ _ s)

end

section

variable (S F R) [S.IsAlgebraic]

/-- The maps from the inverse image of a system `K` to a Weil sheaf `W` are the maps from `K` to the
fixed sections of `W`. -/
def toWeilSheafEquiv (K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R))
    (W : WeilSheaf S F R) :
    ((presheafToSheaf _ _).obj (chartImage F (K ⋙ sheafToPresheaf _ _)) ⟶ W) ≃
      (K ⟶ (fixedSections S F R).obj W) :=
  ((sheafificationAdjunction _ _).homEquiv _ _).trans (.ofBijective _ bijective_toFixedSections)

theorem toWeilSheafEquiv_comp (K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R))
    (W W' : WeilSheaf S F R) (g : W ⟶ W')
    (h : (presheafToSheaf _ _).obj (chartImage F (K ⋙ sheafToPresheaf _ _)) ⟶ W) :
    toWeilSheafEquiv S F R K W' (h ≫ g) =
      toWeilSheafEquiv S F R K W h ≫ (fixedSections S F R).map g := by
  refine (congrArg toFixedSections ((sheafificationAdjunction _ _).homEquiv_naturality_right
    h g)).trans ?_
  rfl

/-- The inverse image of a system of sheaves over the base field, a Weil sheaf. -/
def toWeilSheaf :
    (ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)) ⥤ WeilSheaf S F R :=
  Adjunction.leftAdjointOfEquiv (toWeilSheafEquiv S F R) (toWeilSheafEquiv_comp S F R)

/-- The inverse image is left adjoint to the functor of the fixed sections. -/
def toWeilSheafAdjunction : toWeilSheaf S F R ⊣ fixedSections S F R :=
  Adjunction.adjunctionOfEquivLeft _ _

end

end WebsterWilliamson.QuotientStack
