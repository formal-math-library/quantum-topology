import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionMonoidModule
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Ab

noncomputable section

namespace Canon.Models.TameModuleLevels

open CategoryTheory Limits InjectionMonoid SymmetricSpectrum

variable {W : Type} [AddCommGroup W]

/-- The colimit functor of an increasing chain of subgroups, with the inclusions. -/
def chainFun (A : ℕ → AddSubgroup W) (hA : Monotone A) : ℕ ⥤ AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (A n)
  map h := AddCommGrpCat.ofHom (AddSubgroup.inclusion (hA (leOfHom h)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cocone of inclusions `A n ⊆ W`. -/
def chainCocone (A : ℕ → AddSubgroup W) (hA : Monotone A) : Cocone (chainFun A hA) where
  pt := AddCommGrpCat.of W
  ι :=
    { app n := AddCommGrpCat.ofHom (A n).subtype
      naturality _ _ _ := rfl }

/-- A cocone under a chain takes the same value on `x` from every level containing `x`. -/
theorem chainCocone_eq (A : ℕ → AddSubgroup W) (hA : Monotone A) (s : Cocone (chainFun A hA))
    {n m : ℕ} (x : W) (hn : x ∈ A n) (hm : x ∈ A m) : s.ι.app n ⟨x, hn⟩ = s.ι.app m ⟨x, hm⟩ := by
  rw [← s.w (homOfLE (le_max_left n m)), ← s.w (homOfLE (le_max_right n m))]
  rfl

/-- An exhaustive increasing chain of subgroups has `W` as its colimit. -/
def chainIsColimit (A : ℕ → AddSubgroup W) (hA : Monotone A) (cover : ∀ x : W, ∃ n, x ∈ A n) :
    IsColimit (chainCocone A hA) where
  desc s := AddCommGrpCat.ofHom
    { toFun x := s.ι.app (cover x).choose ⟨x, (cover x).choose_spec⟩
      map_zero' := by
        rw [chainCocone_eq A hA s 0 _ (zero_mem (A 0))]
        exact map_zero (s.ι.app 0).hom
      map_add' x y := by
        have hx := (cover x).choose_spec
        have hy := (cover y).choose_spec
        have hxy := (cover (x + y)).choose_spec
        let K := (cover x).choose ⊔ (cover y).choose
        have hxK : x ∈ A K := hA (le_max_left _ _) hx
        have hyK : y ∈ A K := hA (le_max_right _ _) hy
        rw [chainCocone_eq A hA s x hx hxK, chainCocone_eq A hA s y hy hyK,
          chainCocone_eq A hA s (x + y) hxy (add_mem hxK hyK)]
        exact (s.ι.app K).hom.map_add (⟨x, hxK⟩ : A K) ⟨y, hyK⟩ }
  fac s n := by
    ext ⟨x, hx⟩
    exact chainCocone_eq A hA s x _ hx
  uniq s m hm := by
    ext x
    exact ConcreteCategory.congr_hom (hm (cover x).choose) ⟨x, (cover x).choose_spec⟩

/-- `colim_n A n ≅ W` for an exhaustive increasing chain. -/
def chainIso (A : ℕ → AddSubgroup W) (hA : Monotone A) (cover : ∀ x : W, ∃ n, x ∈ A n) :
    colimit (chainFun A hA) ≅ AddCommGrpCat.of W :=
  colimit.isoColimitCocone ⟨_, chainIsColimit A hA cover⟩

/-- The class of `x ∈ A n` in the colimit goes to `x ∈ W`. -/
theorem chainIso_hom_ι (A : ℕ → AddSubgroup W) (hA : Monotone A) (cover : ∀ x : W, ∃ n, x ∈ A n)
    (n : ℕ) (x : A n) :
    (chainIso A hA cover).hom (colimit.ι (chainFun A hA) n x) = (x : W) :=
  ConcreteCategory.congr_hom (colimit.isoColimitCocone_ι_hom ⟨_, chainIsColimit A hA cover⟩ n) x

variable {_ : Module ℤ W} (ρ : Representation ℤ InjectionMonoid W)

/-- The level `n` part in degree `k`: `W^(n)` if `k + n ≥ 2`, `0` below. -/
def levelSub (k : ℤ) (n : ℕ) : AddSubgroup W where
  carrier := {x | x ∈ filtration ρ n ∧ (k + n < 2 → x = 0)}
  zero_mem' := ⟨zero_mem _, fun _ => rfl⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun h => by rw [ha.2 h, hb.2 h, add_zero]⟩
  neg_mem' ha := ⟨neg_mem ha.1, fun h => by rw [ha.2 h, neg_zero]⟩

/-- The level parts increase with `n`. -/
theorem levelSub_mono (k : ℤ) : Monotone (levelSub ρ k) := fun n m h x hx =>
  ⟨fun f hf => hx.1 f ((Nat.cast_le.2 h).trans hf), fun h' => hx.2 (by omega)⟩

/-- For tame `W`, every element lies in some level part of degree `k`. -/
theorem levelSub_cover (k : ℤ) (tame : ∀ x : W, ∃ n, x ∈ filtration ρ n) (x : W) :
    ∃ n, x ∈ levelSub ρ k n := by
  obtain ⟨n, hn⟩ := tame x
  refine ⟨n + (2 - k).toNat, fun f hf => hn f ((Nat.cast_le.2 (Nat.le_add_right _ _)).trans hf),
    fun h => ?_⟩
  have := Int.self_le_toNat (2 - k)
  omega

/-- `permExtend n σ` preserves the level `n` part. -/
theorem perm_mem_levelSub (k : ℤ) {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : W}
    (hx : x ∈ levelSub ρ k n) : ρ (permExtend n σ) x ∈ levelSub ρ k n := by
  refine ⟨fun f hf => ?_, fun h => by rw [hx.2 h, map_zero]⟩
  have ext (τ : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < n) : (permExtend n τ).1 i = τ ⟨i, hi⟩ :=
    τ.extendDomain_apply_subtype Fin.equivSubtype hi
  have e : f * permExtend n σ = permExtend n σ * (permExtend n σ⁻¹ * f * permExtend n σ) := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply]
  refine congrArg _ (hx.1 _ ?_)
  unfold fixLength
  refine le_iInf₂ fun i hi => Nat.cast_le.2 (not_lt.1 fun hin => hi ?_)
  show (permExtend n σ⁻¹).1 (f.1 ((permExtend n σ).1 i)) = i
  have hfix : f.1 (σ ⟨i, hin⟩) = σ ⟨i, hin⟩ := by
    by_contra hne
    unfold fixLength at hf
    exact (σ ⟨i, hin⟩).2.not_ge (Nat.cast_le.1 (hf.trans (iInf₂_le (σ ⟨i, hin⟩ : ℕ) hne)))
  rw [ext σ i hin, hfix, ext σ⁻¹ _ (σ ⟨i, hin⟩).2, Fin.eta]
  simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]

/-- An `M`-map `W → V` maps the level `n` part of `W` into that of `V`. -/
theorem map_mem_levelSub {V : Type} [AddCommGroup V] {_ : Module ℤ V}
    (τ : Representation ℤ InjectionMonoid V) (φ : W →ₗ[ℤ] V)
    (hφ : ∀ f x, φ (ρ f x) = τ f (φ x)) (k : ℤ) {n : ℕ} {x : W} (hx : x ∈ levelSub ρ k n) :
    φ x ∈ levelSub τ k n :=
  ⟨fun f hf => by rw [← hφ, hx.1 f hf], fun h => by rw [hx.2 h, map_zero]⟩

/-- A tame `M`-module: an abelian group with an `M`-action every element of which lies in some
filtration level. -/
structure TMod where
  /-- The underlying group. -/
  G : AddCommGrpCat.{0}
  /-- The action of `M`. -/
  ρ : Representation ℤ InjectionMonoid G
  /-- Every element lies in some `G^(n)`. -/
  tame : ∀ x : G, ∃ n, x ∈ filtration ρ n

/-- An `M`-map of tame `M`-modules. -/
@[ext] structure TMod.Hom (X Y : TMod) where
  /-- The underlying homomorphism. -/
  hom : X.G ⟶ Y.G
  /-- It commutes with the `M`-action. -/
  comm : ∀ f x, hom (X.ρ f x) = Y.ρ f (hom x)

/-- Tame `M`-modules and `M`-maps. -/
scoped instance : Category TMod where
  Hom := TMod.Hom
  id X := ⟨𝟙 _, fun _ _ => rfl⟩
  comp a b := ⟨a.hom ≫ b.hom, fun f x => by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, a.comm, b.comm]⟩

/-- Two `M`-maps with the same underlying homomorphism agree. -/
theorem hom_ext {X Y : TMod} {a b : X ⟶ Y} (h : a.hom = b.hom) : a = b := TMod.Hom.ext h

/-- The identity has the identity as underlying map. -/
theorem id_hom (X : TMod) : (𝟙 X : X ⟶ X).hom = 𝟙 X.G := rfl

/-- Composition of underlying maps. -/
theorem comp_hom {X Y Z : TMod} (a : X ⟶ Y) (b : Y ⟶ Z) : (a ≫ b).hom = a.hom ≫ b.hom := rfl

/-- The underlying group of a tame `M`-module. -/
def forget : TMod ⥤ AddCommGrpCat.{0} where
  obj X := X.G
  map a := a.hom

/-- The filtration levels of an `M`-module increase with `n`. -/
theorem filtration_mono {W : Type} [AddCommGroup W] {_ : Module ℤ W}
    (ρ : Representation ℤ InjectionMonoid W) {n m : ℕ} (h : n ≤ m) :
    filtration ρ n ≤ filtration ρ m := fun _ hx f hf => hx f ((Nat.cast_le.2 h).trans hf)

variable {X Y : TMod} (g : X ⟶ Y)

/-- `M` acting on `ker g`. -/
def kerAct (f : InjectionMonoid) : g.hom.hom.ker →+ g.hom.hom.ker :=
  ((X.ρ f).toAddMonoidHom.comp g.hom.hom.ker.subtype).codRestrict _ fun x => by
    change g.hom (X.ρ f x.1) = 0
    rw [g.comm, show g.hom x.1 = 0 from x.2, map_zero]

/-- `M` acting on `coker g`. -/
def cokerAct (f : InjectionMonoid) : (Y.G ⧸ g.hom.hom.range) →+ (Y.G ⧸ g.hom.hom.range) :=
  QuotientAddGroup.map _ _ (Y.ρ f).toAddMonoidHom fun _ ⟨x, hx⟩ => ⟨X.ρ f x, by
    change g.hom (X.ρ f x) = _
    rw [g.comm, show g.hom x = _ from hx]; rfl⟩

/-- `ker g × coker g` with the diagonal `M`-action. -/
def triRep : Representation ℤ InjectionMonoid (g.hom.hom.ker × (Y.G ⧸ g.hom.hom.range)) where
  toFun f := (AddMonoidHom.prodMap (kerAct g f) (cokerAct g f)).toIntLinearMap
  map_one' := LinearMap.ext fun ⟨a, b⟩ => by
    induction b using QuotientAddGroup.induction_on
    refine Prod.ext (Subtype.ext ?_) ?_
    · change X.ρ 1 a.1 = a.1
      rw [map_one, Module.End.one_apply]
    · change (QuotientAddGroup.mk (Y.ρ 1 _) : Y.G ⧸ g.hom.hom.range) = _
      rw [map_one, Module.End.one_apply]; rfl
  map_mul' f f' := LinearMap.ext fun ⟨a, b⟩ => by
    induction b using QuotientAddGroup.induction_on
    refine Prod.ext (Subtype.ext ?_) ?_
    · change X.ρ (f * f') a.1 = X.ρ f (X.ρ f' a.1)
      rw [map_mul, Module.End.mul_apply]
    · change (QuotientAddGroup.mk (Y.ρ (f * f') _) : Y.G ⧸ g.hom.hom.range) =
        QuotientAddGroup.mk (Y.ρ f (Y.ρ f' _))
      rw [map_mul, Module.End.mul_apply]

/-- `ker g × coker g` is tame. -/
theorem triRep_tame (z : g.hom.hom.ker × (Y.G ⧸ g.hom.hom.range)) :
    ∃ n, z ∈ filtration (triRep g) n := by
  obtain ⟨a, b⟩ := z
  induction b using QuotientAddGroup.induction_on with
  | H y =>
  obtain ⟨n, hn⟩ := X.tame a.1
  obtain ⟨m, hm⟩ := Y.tame y
  refine ⟨max n m, fun f hf => Prod.ext (Subtype.ext ?_) ?_⟩
  · exact filtration_mono X.ρ (le_max_left n m) hn f hf
  · change (QuotientAddGroup.mk (Y.ρ f y) : Y.G ⧸ g.hom.hom.range) = QuotientAddGroup.mk y
    rw [filtration_mono Y.ρ (le_max_right n m) hm f hf]

/-- `ker g × coker g` as a tame `M`-module: the fibre and the cone of `g`. -/
def tri : TMod := ⟨AddCommGrpCat.of (g.hom.hom.ker × (Y.G ⧸ g.hom.hom.range)), triRep g,
  triRep_tame g⟩

/-- The map of `ker × coker` induced by a commutative square of `M`-maps. -/
def triMap {f g : Arrow TMod} (φ : f ⟶ g) : tri f.hom ⟶ tri g.hom where
  hom := AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    ((φ.left.hom.hom.comp f.hom.hom.hom.ker.subtype).codRestrict g.hom.hom.hom.ker fun x => by
      change g.hom.hom (φ.left.hom x.1) = 0
      rw [← ConcreteCategory.comp_apply, ← comp_hom, Arrow.w, comp_hom,
        ConcreteCategory.comp_apply, show f.hom.hom x.1 = 0 from x.2, map_zero])
    (QuotientAddGroup.map _ _ φ.right.hom.hom fun _ ⟨x, hx⟩ =>
      ⟨φ.left.hom x, by
        rw [← hx, ← ConcreteCategory.comp_apply, ← comp_hom, Arrow.w, comp_hom,
          ConcreteCategory.comp_apply]⟩))
  comm f' z := by
    obtain ⟨a, b⟩ := z
    induction b using QuotientAddGroup.induction_on
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact φ.left.comm f' a.1
    · exact congrArg (QuotientAddGroup.mk (s := g.hom.hom.hom.range)) (φ.right.comm f' _)

/-- `ker × coker` as a functor on arrows of tame `M`-modules. -/
def triFunctor : Arrow TMod ⥤ TMod where
  obj f := tri f.hom
  map φ := triMap φ
  map_id _ := hom_ext (AddCommGrpCat.ext fun ⟨_, y⟩ => by
    induction y using QuotientAddGroup.induction_on
    rfl)
  map_comp _ _ := hom_ext (AddCommGrpCat.ext fun ⟨_, y⟩ => by
    induction y using QuotientAddGroup.induction_on
    rfl)

/-- The inclusion `Y → coker g → ker g × coker g`, natural in `g`. -/
def triInclTrans : Arrow.rightFunc ⟶ triFunctor where
  app f :=
    { hom := AddCommGrpCat.ofHom ((AddMonoidHom.inr _ _).comp
        (QuotientAddGroup.mk' f.hom.hom.hom.range))
      comm := fun _ _ => Prod.ext (Subtype.ext (map_zero _).symm) rfl }
  naturality _ _ _ := hom_ext (AddCommGrpCat.ext fun _ =>
    Prod.ext (Subtype.ext (map_zero _).symm) rfl)

/-- The projection `ker g × coker g → X`, natural in `g`. -/
def triProjTrans : triFunctor ⟶ Arrow.leftFunc where
  app f :=
    { hom := AddCommGrpCat.ofHom (f.hom.hom.hom.ker.subtype.comp (AddMonoidHom.fst _ _))
      comm := fun _ _ => rfl }
  naturality _ _ _ := hom_ext (AddCommGrpCat.ext fun _ => rfl)

/-- Elementwise criterion for exactness of `A → B → D` in `AddCommGrpCat`. -/
theorem exact_mk₂ {A B D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ D) (w : ∀ x, b (a x) = 0)
    (h : ∀ y, b y = 0 → ∃ x, a x = y) : (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext w) ((ShortComplex.ab_exact_iff _).2 h)

/-- Four arrows are exact when each consecutive pair is. -/
theorem exact_mk₄ {A₀ A₁ A₂ A₃ A₄ : AddCommGrpCat.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃)
    (d : A₃ ⟶ A₄) (h₁ : (ComposableArrows.mk₂ a b).Exact) (h₂ : (ComposableArrows.mk₂ b c).Exact)
    (h₃ : (ComposableArrows.mk₂ c d).Exact) : (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ h₁ (ComposableArrows.exact_of_δ₀ h₂ h₃)

/-- `ker g × coker g → X → Y` is exact on underlying groups. -/
theorem exact_triProj (f : Arrow TMod) :
    (ComposableArrows.mk₂ (triProjTrans.app f).hom f.hom.hom).Exact :=
  exact_mk₂ _ _ (fun x => AddMonoidHom.mem_ker.1 x.1.2)
    (fun y hy => ⟨(⟨y, AddMonoidHom.mem_ker.2 hy⟩, 0), rfl⟩)

/-- `X → Y → ker g × coker g` is exact on underlying groups. -/
theorem exact_triIncl (f : Arrow TMod) :
    (ComposableArrows.mk₂ f.hom.hom (triInclTrans.app f).hom).Exact :=
  exact_mk₂ _ _ (fun x => Prod.ext rfl ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩))
    (fun _ hy => (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.snd hy))

/-- `Y → ker g × coker g → X` is exact on underlying groups. -/
theorem exact_triIncl_triProj (f : Arrow TMod) :
    (ComposableArrows.mk₂ (triInclTrans.app f).hom (triProjTrans.app f).hom).Exact :=
  exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.2
    exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)

/-- The zero `M`-module. -/
def zero : TMod :=
  ⟨AddCommGrpCat.of PUnit, Representation.trivial ℤ _ _, fun _ => ⟨0, fun _ _ => rfl⟩⟩

/-- `ℤ` with the trivial `M`-action. -/
def trivInt : TMod :=
  ⟨AddCommGrpCat.of ℤ, Representation.trivial ℤ _ _, fun _ => ⟨0, fun _ _ => rfl⟩⟩

/-- The constant functor at the zero module. -/
def collapseQ : TMod ⥤ TMod where
  obj _ := zero
  map _ := 𝟙 _

/-- The zero map into a module whose group is trivial. -/
def toSub {X Y : TMod} (hY : Subsingleton Y.G) : X ⟶ Y :=
  ⟨AddCommGrpCat.ofHom 0, fun _ _ => Subsingleton.elim _ _⟩

/-- The collapse setting on tame `M`-modules: `π̂_k` the underlying group for every `k`,
`S¹ ∧ − = Ω = 𝟭`, `Q X = 0`, every map a stable equivalence, the Ω-spectra the zero modules
(against Example 8.10, where `HW` is an Ω-spectrum iff `M` acts trivially), fibre and cone
`ker × coker` with the diagonal `M`-action. -/
def collapseSetting : HomotopySetting.{0} TMod where
  naive _ := forget
  stableEquivalence := fun _ _ _ => True
  IsOmegaSpectrum X := Subsingleton X.G
  hasTwoOutOfThreeProperty := inferInstanceAs (⊤ : MorphismProperty _).HasTwoOutOfThreeProperty
  stableEquivalence_of_isIso_naive _ _ := trivial
  Q := collapseQ
  η := { app := fun _ => toSub (inferInstanceAs (Subsingleton PUnit)),
         naturality := fun _ _ _ => hom_ext (AddCommGrpCat.ext fun _ => rfl) }
  isOmegaSpectrum_Q _ := inferInstanceAs (Subsingleton PUnit)
  stableEquivalence_η _ := trivial
  stableEquivalence_Q _ _ := trivial
  isIso_naive _ _ _ _ _ hX hY := ⟨⟨AddCommGrpCat.ofHom 0,
    AddCommGrpCat.ext fun _ => @Subsingleton.elim _ hX _ _,
    AddCommGrpCat.ext fun _ => @Subsingleton.elim _ hY _ _⟩⟩
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  stableEquivalence_susp _ _ := trivial
  stableEquivalence_loop _ _ := trivial
  stableEquivalence_unit _ := trivial
  isOmegaSpectrum_loop h := h
  naiveSusp _ := 𝟙 _
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app _ _ := Category.id_comp _
  free _ _ := trivInt
  freeClass _ _ _ f := f.hom (1 : ℤ)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective _ _ X hX _ := ⟨toSub hX, @Subsingleton.elim _ hX _ _⟩
  sphere := trivInt
  sphereIso := Iso.refl _
  fiber := triFunctor
  fiberIncl := triInclTrans
  fiberProj := triProjTrans
  exact_naive_fiber _ _ _ f := exact_mk₄ _ _ _ _ (exact_triProj (Arrow.mk f))
    (exact_triIncl (Arrow.mk f)) (exact_triIncl_triProj (Arrow.mk f))
  stableEquivalence_fiber_map _ _ _ := trivial
  isOmegaSpectrum_fiber {f} hX hY := ⟨fun a b =>
    Prod.ext (Subtype.ext (@Subsingleton.elim _ hX _ _)) (by
      induction a.2 using QuotientAddGroup.induction_on with
      | H y => induction b.2 using QuotientAddGroup.induction_on with
        | H y' => exact congrArg _ (@Subsingleton.elim _ hY y y'))⟩
  cone := triFunctor
  coneIncl := triInclTrans
  coneProj := triProjTrans
  exact_naive_cone _ _ _ f := exact_mk₄ _ _ _ _ (exact_triIncl (Arrow.mk f))
    (exact_triIncl_triProj (Arrow.mk f)) (exact_triProj (Arrow.mk f))
  stableEquivalence_cone_map _ _ _ := trivial
  fiberToLoopCone := (Functor.rightUnitor triFunctor).inv
  stableEquivalence_fiberToLoopCone _ := trivial
  map_fiberIncl_comp_fiberToLoopCone _ _ :=
    AddCommGrpCat.ext fun _ => Subsingleton.elim (α := PUnit) _ _
  map_fiberToLoopCone_comp_loop_map_coneProj _ _ := rfl

end Canon.Models.TameModuleLevels
