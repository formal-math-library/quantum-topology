import Canon.Lemmas.Homology.ExtInterchange
import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction
import Canon.Lemmas.LanglandsStatement.YonedaDuality
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# The projection formula from a duality and a bijective Gysin map

Let `F` be exact, `g` a class of `F O` under `O'` of degree `d` with `x ↦ g · F x` bijective, and
let composition pair perfectly through functionals on both sides. Then one class `τ` of `O'` over
`F O`, the trace, generates the classes of `O'` over every image. So for a natural comparison of
two restrictions, a map on the extensions of the restriction of `O` and one on those of `O'` that
correspond under the push of extensions have cup products corresponding under `x ↦ g · F x`; such
maps exist downwards always and upwards when the push is injective.

## Main results

* `SatakeTheory.CupTransfer.exists_trace`, `SatakeTheory.CupTransfer.surjective_comp_trace`: the trace.
* `SatakeTheory.CupTransfer.comp_eq_of_correspond`: the projection formula.
* `SatakeTheory.CupTransfer.exists_correspond_lower`,
  `SatakeTheory.CupTransfer.exists_correspond_upper`: corresponding maps.
-/

noncomputable section

universe w t v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsStatement

namespace SatakeTheory.CupTransfer

variable {k : Type t} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {O : C} {O' : D} {d N N' : ℕ} (g : Ext O' (F.obj O) d) (τ : Ext (F.obj O) O' d)

/-- A class pushed forward between the class and the trace. -/
def pushTop (hN : d + N + d = N') : Ext O O N →ₗ[k] Ext O' O' N' where
  toFun c := (g.comp (c.mapExactFunctor F) rfl).comp τ hN
  map_add' c c' := by simp [Ext.mapExactFunctor_add]
  map_smul' r c := by
    have h : (r • c).mapExactFunctor F = r • c.mapExactFunctor F :=
      (F.mapExtLinearMap k O O N).map_smul r c
    simp [h]

/-- The pushed class of a composite. -/
theorem pushTop_comp (hN : d + N + d = N') {M : C} {q l : ℕ} (h : q + l = N) (x : Ext O M q)
    (y : Ext M O l) :
    pushTop (k := k) F g τ hN (x.comp y h) =
      (g.comp (x.mapExactFunctor F) rfl).comp ((y.mapExactFunctor F).comp τ rfl)
        (show d + q + (l + d) = N' by omega) := by
  subst h
  change (g.comp ((x.comp y rfl).mapExactFunctor F) rfl).comp τ hN = _
  rw [Ext.mapExactFunctor_comp, ← Ext.comp_assoc g _ _ rfl rfl (by omega),
    Ext.comp_assoc (g.comp (x.mapExactFunctor F) rfl) _ τ _ rfl (by omega)]

variable (tr : Module.Dual k (Ext O O N)) (tr' : Module.Dual k (Ext O' O' N'))

/-- **The trace.** The class that pushes the functional to the functional. -/
theorem exists_trace (hN : d + N + d = N') [FiniteDimensional k (Ext O O N)]
    (hg : Function.Bijective fun x : Ext O O N => g.comp (x.mapExactFunctor F) rfl)
    (hY : Function.Bijective ((yonedaMap k O' N' (F.obj O) (d + N) d hN).compr₂ tr')) :
    ∃ τ : Ext (F.obj O) O' d, ∀ c, tr' (pushTop (k := k) F g τ hN c) = tr c := by
  let G : Ext O O N →ₗ[k] Ext O' (F.obj O) (d + N) :=
    g.precompOfLinear k (F.obj O) rfl ∘ₗ F.mapExtLinearMap k O O N
  have hG : Function.Bijective G := hg
  let E := (LinearEquiv.ofBijective G hG).trans (LinearEquiv.ofBijective _ hY)
  have : FiniteDimensional k (Module.Dual k (Ext (F.obj O) O' d)) := Module.Finite.equiv E
  have : FiniteDimensional k (Ext (F.obj O) O' d) := (Module.finite_dual_iff k).1 this
  obtain ⟨τ, hτ⟩ := (Module.evalEquiv k (Ext (F.obj O) O' d)).surjective
    (tr ∘ₗ E.symm.toLinearMap)
  refine ⟨τ, fun c => ?_⟩
  refine (LinearMap.congr_fun hτ (E c)).trans ?_
  exact congrArg tr (E.symm_apply_apply c)

/-- **The trace generates.** Classes of `O'` over an image come through the trace. -/
theorem surjective_comp_trace (hN : d + N + d = N')
    (hτ : ∀ c, tr' (pushTop (k := k) F g τ hN c) = tr c) {M : C} {q l : ℕ} (hql : q + l = N)
    (hg : Function.Bijective fun x : Ext O M q => g.comp (x.mapExactFunctor F) rfl)
    (hX : Function.Injective ((yonedaMap k O N M q l hql).compr₂ tr))
    (hY : Function.Surjective
      ((yonedaMap k O' N' (F.obj M) (d + q) (l + d) (by omega)).compr₂ tr')) :
    Function.Surjective fun y : Ext M O l => (y.mapExactFunctor F).comp τ rfl := by
  let ψ : Ext M O l →ₗ[k] Ext (F.obj M) O' (l + d) :=
    { toFun := fun y => (y.mapExactFunctor F).comp τ rfl
      map_add' := fun y y' => by simp [Ext.mapExactFunctor_add]
      map_smul' := fun c y => by
        have h : (c • y).mapExactFunctor F = c • y.mapExactFunctor F :=
          (F.mapExtLinearMap k M O l).map_smul c y
        simp [h] }
  refine (LinearMap.dualMap_injective_iff (f := ψ)).1
    ((injective_iff_map_eq_zero _).2 fun η hη => ?_)
  obtain ⟨z, rfl⟩ := hY η
  obtain ⟨x, rfl⟩ := hg.2 z
  suffices hx : x = 0 by simp [hx]
  refine hX ((LinearMap.ext fun y => ?_).trans (map_zero _).symm)
  have h := LinearMap.congr_fun hη y
  refine Eq.trans ?_ h
  change tr (x.comp y hql) = tr' _
  rw [← hτ, pushTop_comp F g τ hN hql]
  rfl

/-- A functional on the extensions is that of exactly one map commuting with endomorphisms. -/
theorem exists_equivariant {A : C} {i : ℕ} (hO : Function.Bijective
      ((yonedaMap k O N O N 0 (add_zero N)).compr₂ tr)) (ξ : Module.Dual k (Ext A O i)) :
    ∃ φ : Ext A O i →ₗ[k] Ext O O N,
      (∀ b, tr (φ b) = ξ b) ∧
        ∀ (f : O ⟶ O) b, φ (b.comp (Ext.mk₀ f) (add_zero i)) =
          (φ b).comp (Ext.mk₀ f) (add_zero N) := by
  let T := LinearEquiv.ofBijective _ hO
  let act : Ext A O i →ₗ[k] Ext O O 0 →ₗ[k] Ext A O i :=
    LinearMap.mk₂ k (fun b y => b.comp y (add_zero i)) (fun _ _ _ => Ext.add_comp _ _ _ _)
      (fun c b y => Ext.smul_comp b y _ c) (fun _ _ _ => Ext.comp_add _ _ _ _)
      (fun c b y => Ext.comp_smul b y _ c)
  let φ := T.symm.toLinearMap.comp (act.compr₂ ξ)
  have key : ∀ b y, tr ((φ b).comp y (add_zero N)) = ξ (b.comp y (add_zero i)) := fun b y =>
    LinearMap.congr_fun (T.apply_symm_apply (act.compr₂ ξ b)) y
  refine ⟨φ, fun b => ?_, fun f b => hO.1 (LinearMap.ext fun y => ?_)⟩
  · have := key b (Ext.mk₀ (𝟙 O))
    rwa [Ext.comp_mk₀_id, Ext.comp_mk₀_id] at this
  · change tr ((φ _).comp y (add_zero _)) = tr (((φ b).comp _ (add_zero _)).comp y (add_zero _))
    refine (key _ y).trans ((congrArg ξ ?_).trans
      ((key b ((Ext.mk₀ f).comp y (add_zero 0))).symm.trans
      (congrArg tr ?_)))
    · exact Ext.comp_assoc_of_second_deg_zero _ _ _ _
    · exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

section Correspond

variable (G : C ⥤ C) (G' : D ⥤ D) [G'.Additive] [PreservesFiniteLimits G']
  [PreservesFiniteColimits G'] (η : F ⋙ G' ⟶ G ⋙ F)

/-- The push of extensions of the restriction of `O` to those of the restriction of `O'`. -/
def pushExt (i : ℕ) : Ext (G.obj O) O i →ₗ[k] Ext (G'.obj O') O' (d + i + d) where
  toFun b := (((g.mapExactFunctor G').comp (Ext.mk₀ (η.app O)) (add_zero d)).comp
    (b.mapExactFunctor F) rfl).comp τ rfl
  map_add' b b' := by simp [Ext.mapExactFunctor_add]
  map_smul' r b := by
    have h : (r • b).mapExactFunctor F = r • b.mapExactFunctor F :=
      (F.mapExtLinearMap k (G.obj O) O i).map_smul r b
    simp [h]

/-- **The projection formula.** If `φ'` corresponds to `φ`, then `φ ∪ x = y` gives
`φ' ∪ (g · F x) = g · F y`. -/
theorem comp_eq_of_correspond [EnoughInjectives C] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (r : 𝟭 C ⟶ G) (r' : 𝟭 D ⟶ G') (hN : d + N + d = N') {i : ℕ}
    (φ : Ext (G.obj O) O i →ₗ[k] Ext O O N)
    (φ' : Ext (G'.obj O') O' (d + i + d) →ₗ[k] Ext O' O' N')
    (hφ : ∀ b, φ' (pushExt (k := k) F g τ G G' η i b) = pushTop (k := k) F g τ hN (φ b))
    {M : C} [IsIso (r.app M)] (hr : F.map (r.app M) = r'.app (F.obj M) ≫ η.app M)
    {q q' l : ℕ} (hi : q + l = i) (hq : q' + l = N)
    (hgen : Function.Surjective fun y : Ext M O l => (y.mapExactFunctor F).comp τ rfl)
    [IsIso (r'.app (F.obj M))]
    (x : Ext O M q) (y : Ext O M q')
    (hy : ∀ b : Ext (G.obj M) O l, y.comp ((Ext.mk₀ (r.app M)).comp b (zero_add l)) hq =
      φ ((x.mapExactFunctor G).comp b hi))
    (b : Ext (G'.obj (F.obj M)) O' (l + d)) :
    (g.comp (y.mapExactFunctor F) rfl).comp
        ((Ext.mk₀ (r'.app (F.obj M))).comp b (zero_add _)) (show d + q' + (l + d) = N' by omega) =
      φ' (((g.comp (x.mapExactFunctor F) rfl).mapExactFunctor G').comp b
        (show d + q + (l + d) = d + i + d by omega)) := by
  obtain ⟨β, hβ⟩ := hgen ((Ext.mk₀ (r'.app (F.obj M))).comp b (zero_add _))
  let b₀ := (Ext.mk₀ (inv (r.app M))).comp β (zero_add l)
  have hb₀ : (Ext.mk₀ (r.app M)).comp b₀ (zero_add l) = β := by simp [b₀]
  have hb : b = (Ext.mk₀ (η.app M)).comp ((b₀.mapExactFunctor F).comp τ rfl) (zero_add _) := by
    have h1 : b = (Ext.mk₀ (inv (r'.app (F.obj M)))).comp
        ((β.mapExactFunctor F).comp τ rfl) (zero_add _) := by
      simp only at hβ
      rw [hβ]
      simp
    rw [h1, ← hb₀, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, hr,
      Ext.comp_assoc (Ext.mk₀ (r'.app (F.obj M) ≫ η.app M)) _ τ (zero_add l) rfl (by omega),
      ← Ext.mk₀_comp_mk₀, Ext.comp_assoc (Ext.mk₀ (r'.app (F.obj M))) _ _ (zero_add 0)
        (zero_add (l + d)) (by omega)]
    simp
  have hl : (g.comp (y.mapExactFunctor F) rfl).comp
      ((Ext.mk₀ (r'.app (F.obj M))).comp b (zero_add _)) (show d + q' + (l + d) = N' by omega) =
      pushTop (k := k) F g τ hN (φ ((x.mapExactFunctor G).comp b₀ hi)) := by
    rw [← hy b₀, hb₀, pushTop_comp F g τ hN hq]
    exact congrArg (fun z => Ext.comp _ z _) hβ.symm
  rw [hl, ← hφ, hb]
  clear_value b₀
  refine congrArg φ' ?_
  have hnat : ((x.mapExactFunctor F).mapExactFunctor G').comp (Ext.mk₀ (η.app M)) (add_zero q) =
      (Ext.mk₀ (η.app O)).comp ((x.mapExactFunctor G).mapExactFunctor F) (zero_add q) :=
    LanglandsSatake.ExtAction.mapExactFunctor_square F G' G F η x
  subst hi
  change (((g.mapExactFunctor G').comp (Ext.mk₀ (η.app O)) (add_zero d)).comp
    (((x.mapExactFunctor G).comp b₀ rfl).mapExactFunctor F) rfl).comp τ rfl = _
  simp only [Ext.mapExactFunctor_comp]
  rw [Ext.comp_assoc (g.mapExactFunctor G') ((x.mapExactFunctor F).mapExactFunctor G') _
      rfl (show q + (l + d) = q + l + d by omega) (by omega),
    ← Ext.comp_assoc_of_second_deg_zero ((x.mapExactFunctor F).mapExactFunctor G'), hnat,
    Ext.comp_assoc _ _ τ rfl rfl (by omega),
    Ext.comp_assoc (g.mapExactFunctor G') _ _ (add_zero d) (zero_add (q + l + d)) (by omega)]
  refine congrArg (fun z => Ext.comp _ z _) ?_
  rw [Ext.comp_assoc _ (b₀.mapExactFunctor F) τ rfl rfl (by omega),
    Ext.comp_assoc (Ext.mk₀ (η.app O)) _ ((b₀.mapExactFunctor F).comp τ rfl) (zero_add q)
      (show q + (l + d) = q + l + d by omega) (by omega)]

variable {i : ℕ}

/-- The push of extensions of an endomorphism. -/
theorem pushExt_comp (b : Ext (G.obj O) O i) (f : O' ⟶ O') (f₀ : O ⟶ O)
    (hf : τ.comp (Ext.mk₀ f) (add_zero d) = (Ext.mk₀ (F.map f₀)).comp τ (zero_add d)) :
    (pushExt (k := k) F g τ G G' η i b).comp (Ext.mk₀ f) (add_zero _) =
      pushExt (k := k) F g τ G G' η i (b.comp (Ext.mk₀ f₀) (add_zero i)) := by
  simp only [pushExt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Ext.comp_assoc_of_third_deg_zero, hf, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero]
  exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

/-- The pushed class of an endomorphism. -/
theorem pushTop_comp_mk₀ (hN : d + N + d = N') (c : Ext O O N) (f : O' ⟶ O') (f₀ : O ⟶ O)
    (hf : τ.comp (Ext.mk₀ f) (add_zero d) = (Ext.mk₀ (F.map f₀)).comp τ (zero_add d)) :
    (pushTop (k := k) F g τ hN c).comp (Ext.mk₀ f) (add_zero _) =
      pushTop (k := k) F g τ hN (c.comp (Ext.mk₀ f₀) (add_zero N)) := by
  simp only [pushTop, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Ext.comp_assoc_of_third_deg_zero, hf, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero]

variable (hO : Function.Bijective ((yonedaMap k O N O N 0 (add_zero N)).compr₂ tr))
  (hO' : Function.Bijective ((yonedaMap k O' N' O' N' 0 (add_zero N')).compr₂ tr'))
  (hend : ∀ f : O' ⟶ O', ∃ f₀ : O ⟶ O,
    τ.comp (Ext.mk₀ f) (add_zero d) = (Ext.mk₀ (F.map f₀)).comp τ (zero_add d))
  (hN : d + N + d = N') (hτ : ∀ c, tr' (pushTop (k := k) F g τ hN c) = tr c)

include hO' hend hτ in
/-- Maps with corresponding functionals correspond. -/
theorem correspond_of_functional (φ : Ext (G.obj O) O i →ₗ[k] Ext O O N)
    (φ' : Ext (G'.obj O') O' (d + i + d) →ₗ[k] Ext O' O' N')
    (hφ : ∀ (f : O ⟶ O) b, φ (b.comp (Ext.mk₀ f) (add_zero i)) =
      (φ b).comp (Ext.mk₀ f) (add_zero N))
    (hφ' : ∀ (f : O' ⟶ O') b, φ' (b.comp (Ext.mk₀ f) (add_zero _)) =
      (φ' b).comp (Ext.mk₀ f) (add_zero N'))
    (h : ∀ b, tr' (φ' (pushExt (k := k) F g τ G G' η i b)) = tr (φ b))
    (b : Ext (G.obj O) O i) :
    φ' (pushExt (k := k) F g τ G G' η i b) = pushTop (k := k) F g τ hN (φ b) := by
  refine hO'.1 (LinearMap.ext fun y => ?_)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective O' O').2 y
  obtain ⟨f₀, hf₀⟩ := hend f
  change tr' ((φ' _).comp (Ext.mk₀ f) (add_zero N')) =
    tr' ((pushTop (k := k) F g τ hN _).comp (Ext.mk₀ f) (add_zero N'))
  rw [← hφ', pushExt_comp F g τ G G' η b f f₀ hf₀, h, pushTop_comp_mk₀ F g τ hN _ f f₀ hf₀, hτ, hφ]

include hO hO' hend hτ in
/-- **Corresponding maps exist downwards, uniquely.** -/
theorem exists_correspond_lower (φ' : Ext (G'.obj O') O' (d + i + d) →ₗ[k] Ext O' O' N')
    (hφ' : ∀ (f : O' ⟶ O') b, φ' (b.comp (Ext.mk₀ f) (add_zero _)) =
      (φ' b).comp (Ext.mk₀ f) (add_zero N')) :
    ∃ φ : Ext (G.obj O) O i →ₗ[k] Ext O O N,
      (∀ (f : O ⟶ O) b, φ (b.comp (Ext.mk₀ f) (add_zero i)) =
        (φ b).comp (Ext.mk₀ f) (add_zero N)) ∧
      ∀ b, φ' (pushExt (k := k) F g τ G G' η i b) = pushTop (k := k) F g τ hN (φ b) := by
  obtain ⟨φ, h, hφ⟩ := exists_equivariant tr hO
    ((tr' ∘ₗ φ') ∘ₗ pushExt (k := k) F g τ G G' η i)
  exact ⟨φ, hφ, correspond_of_functional F g τ tr tr' G G' η hO' hend hN hτ φ φ' hφ hφ'
    fun b => (h b).symm⟩

include hO' hend hτ in
/-- **Corresponding maps exist upwards** when the push is injective. -/
theorem exists_correspond_upper
    (hinj : Function.Injective (pushExt (k := k) F g τ G G' η i))
    (φ : Ext (G.obj O) O i →ₗ[k] Ext O O N)
    (hφ : ∀ (f : O ⟶ O) b, φ (b.comp (Ext.mk₀ f) (add_zero i)) =
      (φ b).comp (Ext.mk₀ f) (add_zero N)) :
    ∃ φ' : Ext (G'.obj O') O' (d + i + d) →ₗ[k] Ext O' O' N',
      (∀ (f : O' ⟶ O') b, φ' (b.comp (Ext.mk₀ f) (add_zero _)) =
        (φ' b).comp (Ext.mk₀ f) (add_zero N')) ∧
      ∀ b, φ' (pushExt (k := k) F g τ G G' η i b) = pushTop (k := k) F g τ hN (φ b) := by
  obtain ⟨ξ, hξ⟩ := exists_comp_eq_of_ker_le (pushExt (k := k) F g τ G G' η i) (tr ∘ₗ φ)
    fun b hb => by rw [hinj (hb.trans (map_zero _).symm), map_zero]
  obtain ⟨φ', h, hφ'⟩ := exists_equivariant tr' hO' ξ
  exact ⟨φ', hφ', correspond_of_functional F g τ tr tr' G G' η hO' hend hN hτ φ φ' hφ hφ'
    fun b => (h _).trans (LinearMap.congr_fun hξ b)⟩

end Correspond

end SatakeTheory.CupTransfer

end
