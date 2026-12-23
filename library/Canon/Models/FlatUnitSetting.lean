import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations

open CategoryTheory Limits

noncomputable section

namespace Canon.Models.FlatUnitSetting

/-- `ℚ[T]`-modules. -/
abbrev Mod : Type 1 := ModuleCat.{0} (Polynomial ℚ)

/-- The variable `T`. -/
abbrev T : Polynomial ℚ := Polynomial.X

/-- The powers of `T`. -/
abbrev Sx : Submonoid (Polynomial ℚ) := Submonoid.powers T

/-- A map whose kernel is `T`-power torsion and whose cokernel is killed by powers of `T`. -/
def TIso {A B : Mod} (h : A ⟶ B) : Prop :=
  (∀ a : A, h.hom a = 0 → ∃ n : ℕ, T ^ n • a = 0) ∧
    (∀ b : B, ∃ (n : ℕ) (a : A), h.hom a = T ^ n • b)

/-- The stable equivalences of the model. -/
def stableEq : MorphismProperty Mod := fun _ _ h => TIso h

/-- An isomorphism is a stable equivalence. -/
theorem tIso_of_bijective {A B : Mod} (h : A ⟶ B) (hb : Function.Bijective h.hom) : TIso h :=
  ⟨fun a ha => ⟨0, by rw [pow_zero, one_smul]; exact hb.1 (ha.trans (map_zero _).symm)⟩,
    fun b => ⟨0, (hb.2 b).choose, by rw [pow_zero, one_smul]; exact (hb.2 b).choose_spec⟩⟩

/-- Stable equivalences compose. -/
theorem tIso_comp {A B D : Mod} (f : A ⟶ B) (g : B ⟶ D) (hf : TIso f) (hg : TIso g) :
    TIso (f ≫ g) := by
  refine ⟨fun a ha => ?_, fun d => ?_⟩
  · obtain ⟨n, hn⟩ := hg.1 (f.hom a) ha
    obtain ⟨m, hm⟩ := hf.1 (T ^ n • a) (by rw [map_smul]; exact hn)
    exact ⟨m + n, by rw [pow_add, mul_smul]; exact hm⟩
  · obtain ⟨n, b, hb⟩ := hg.2 d
    obtain ⟨m, a, ha⟩ := hf.2 b
    refine ⟨m + n, a, ?_⟩
    change g.hom (f.hom a) = _
    rw [ha, map_smul, hb, smul_smul, ← pow_add]

/-- If `g` and `f ≫ g` are stable equivalences, so is `f`. -/
theorem tIso_of_comp_right {A B D : Mod} (f : A ⟶ B) (g : B ⟶ D) (hg : TIso g)
    (hfg : TIso (f ≫ g)) : TIso f := by
  refine ⟨fun a ha => hfg.1 a (by change g.hom (f.hom a) = 0; rw [ha, map_zero]), fun b => ?_⟩
  obtain ⟨n, a, ha⟩ := hfg.2 (g.hom b)
  change g.hom (f.hom a) = _ at ha
  obtain ⟨m, hm⟩ := hg.1 (f.hom a - T ^ n • b) (by rw [map_sub, map_smul, ha, sub_self])
  refine ⟨m + n, T ^ m • a, ?_⟩
  rw [smul_sub, sub_eq_zero] at hm
  rw [map_smul, hm, smul_smul, ← pow_add]

/-- If `f` and `f ≫ g` are stable equivalences, so is `g`. -/
theorem tIso_of_comp_left {A B D : Mod} (f : A ⟶ B) (g : B ⟶ D) (hf : TIso f)
    (hfg : TIso (f ≫ g)) : TIso g := by
  refine ⟨fun b hb => ?_, fun d => ?_⟩
  · obtain ⟨n, a, ha⟩ := hf.2 b
    obtain ⟨m, hm⟩ := hfg.1 a (by change g.hom (f.hom a) = 0; rw [ha, map_smul, hb, smul_zero])
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_smul, ← ha, ← map_smul, hm, map_zero]
  · obtain ⟨n, a, ha⟩ := hfg.2 d
    exact ⟨n, f.hom a, ha⟩

/-- The stable equivalences of the model satisfy two-out-of-three. -/
theorem stableEq_hasTwoOutOfThreeProperty : stableEq.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := tIso_comp f g hf hg
  of_postcomp f g hg hfg := tIso_of_comp_right f g hg hfg
  of_precomp f g hf hfg := tIso_of_comp_left f g hf hfg

/-- The localisation functor `X ↦ X[T⁻¹]`. -/
def loc : Mod ⥤ Mod where
  obj X := ModuleCat.of (Polynomial ℚ) (LocalizedModule Sx X)
  map {X Y} h := ModuleCat.ofHom (IsLocalizedModule.map Sx (LocalizedModule.mkLinearMap Sx X)
    (LocalizedModule.mkLinearMap Sx Y) h.hom)
  map_id _ := ModuleCat.hom_ext (IsLocalizedModule.map_id Sx _)
  map_comp f g := ModuleCat.hom_ext (IsLocalizedModule.map_comp' Sx _ _ _ f.hom g.hom)

/-- The localisation map `η : X → X[T⁻¹]`. -/
def locη : 𝟭 Mod ⟶ loc where
  app X := ModuleCat.ofHom (LocalizedModule.mkLinearMap Sx X)
  naturality X Y h := by
    apply ModuleCat.hom_ext
    exact (IsLocalizedModule.map_comp Sx (LocalizedModule.mkLinearMap Sx X)
      (LocalizedModule.mkLinearMap Sx Y) h.hom).symm

/-- The Ω-spectra of the model: `T` acts bijectively. -/
def IsLocal (X : Mod) : Prop := Function.Bijective (fun x : X => T • x)

/-- `η` is a stable equivalence. -/
theorem tIso_locη (X : Mod) : TIso (locη.app X) := by
  refine ⟨fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨⟨_, n, rfl⟩, hc⟩ := (IsLocalizedModule.eq_zero_iff Sx
      (LocalizedModule.mkLinearMap Sx X)).1 ha
    exact ⟨n, hc⟩
  · obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hs⟩ := IsLocalizedModule.surj Sx
      (LocalizedModule.mkLinearMap Sx X) b
    exact ⟨n, a, hs.symm⟩

/-- A stable equivalence between Ω-spectra is bijective. -/
theorem bijective_of_tIso {A B : Mod} (h : A ⟶ B) (hh : TIso h) (hA : IsLocal A)
    (hB : IsLocal B) : Function.Bijective h.hom := by
  have pA : ∀ n : ℕ, Function.Bijective (fun x : A => T ^ n • x) := fun n => by
    induction n with
    | zero =>
      refine ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩
      · change T ^ 0 • a = T ^ 0 • b at h
        rwa [pow_zero, one_smul, one_smul] at h
      · change T ^ 0 • b = b
        rw [pow_zero, one_smul]
    | succ n ih =>
      have : (fun x : A => T ^ (n + 1) • x) = (fun x : A => T ^ n • x) ∘ (fun x => T • x) :=
        funext fun x => by
          change T ^ (n + 1) • x = T ^ n • T • x
          rw [pow_succ, mul_smul]
      rw [this]; exact ih.comp hA
  have pB : ∀ n : ℕ, Function.Bijective (fun x : B => T ^ n • x) := fun n => by
    induction n with
    | zero =>
      refine ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩
      · change T ^ 0 • a = T ^ 0 • b at h
        rwa [pow_zero, one_smul, one_smul] at h
      · change T ^ 0 • b = b
        rw [pow_zero, one_smul]
    | succ n ih =>
      have : (fun x : B => T ^ (n + 1) • x) = (fun x : B => T ^ n • x) ∘ (fun x => T • x) :=
        funext fun x => by
          change T ^ (n + 1) • x = T ^ n • T • x
          rw [pow_succ, mul_smul]
      rw [this]; exact ih.comp hB
  refine ⟨(injective_iff_map_eq_zero h.hom).2 fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨n, hn⟩ := hh.1 a ha
    exact (pA n).1 (hn.trans (smul_zero _).symm)
  · obtain ⟨n, a, ha⟩ := hh.2 b
    obtain ⟨a', rfl⟩ := (pA n).2 a
    refine ⟨a', (pB n).1 ?_⟩
    change T ^ n • h.hom a' = T ^ n • b
    rw [← map_smul]; exact ha

/-- `X[T⁻¹]` is an Ω-spectrum. -/
theorem isLocal_loc (X : Mod) : IsLocal (loc.obj X) := by
  have hu := IsLocalizedModule.map_units (LocalizedModule.mkLinearMap Sx X)
    (⟨T, Submonoid.mem_powers T⟩ : Sx)
  exact (Module.End.isUnit_iff _).1 hu

/-- The naive groups, the underlying abelian group. -/
abbrev und : Mod ⥤ AddCommGrpCat.{0} := forget₂ (ModuleCat.{0} (Polynomial ℚ)) AddCommGrpCat.{0}

/-- `ker f × coker f`, the fibre and the cone of `f`. -/
def tri {X Y : Mod} (f : X ⟶ Y) : Mod :=
  ModuleCat.of (Polynomial ℚ) (LinearMap.ker f.hom × (Y ⧸ LinearMap.range f.hom))

/-- The projection `ker f × coker f → X`. -/
def triProj {X Y : Mod} (f : X ⟶ Y) : tri f ⟶ X :=
  ModuleCat.ofHom ((LinearMap.ker f.hom).subtype.comp (LinearMap.fst (Polynomial ℚ) _ _))

/-- The inclusion `Y → coker f → ker f × coker f`. -/
def triIncl {X Y : Mod} (f : X ⟶ Y) : Y ⟶ tri f :=
  ModuleCat.ofHom ((LinearMap.inr (Polynomial ℚ) _ _).comp (LinearMap.range f.hom).mkQ)

/-- Elementwise criterion for exactness of `A → B → D` in `AddCommGrpCat`. -/
theorem exact_mk₂ {A B D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ D)
    (w : ∀ x, b (a x) = 0) (h : ∀ y, b y = 0 → ∃ x, a x = y) :
    (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext w) ((ShortComplex.ab_exact_iff _).2 h)

/-- Four arrows are exact when each consecutive pair is. -/
theorem exact_mk₄ {A₀ A₁ A₂ A₃ A₄ : AddCommGrpCat.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂)
    (c : A₂ ⟶ A₃) (d : A₃ ⟶ A₄) (h₁ : (ComposableArrows.mk₂ a b).Exact)
    (h₂ : (ComposableArrows.mk₂ b c).Exact) (h₃ : (ComposableArrows.mk₂ c d).Exact) :
    (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ h₁ (ComposableArrows.exact_of_δ₀ h₂ h₃)

/-- `ker f × coker f → X → Y` is exact. -/
theorem exact_triProj {X Y : Mod} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ (und.map (triProj f)) (und.map f)).Exact :=
  exact_mk₂ _ _ (fun x => x.1.2)
    (fun y hy => ⟨(⟨y, LinearMap.mem_ker.2 hy⟩, 0), rfl⟩)

/-- `X → Y → ker f × coker f` is exact. -/
theorem exact_triIncl {X Y : Mod} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ (und.map f) (und.map (triIncl f))).Exact :=
  exact_mk₂ _ _ (fun x => Prod.ext rfl ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))
    (fun _ hy => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hy))

/-- `Y → ker f × coker f → X` is exact. -/
theorem exact_triIncl_triProj {X Y : Mod} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ (und.map (triIncl f)) (und.map (triProj f))).Exact :=
  exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.2
    exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)

/-- A commutative square, elementwise. -/
theorem w_apply {f g : Arrow Mod} (φ : f ⟶ g) (x : f.left) :
    g.hom.hom (φ.left.hom x) = φ.right.hom (f.hom.hom x) :=
  congrArg (fun k => ModuleCat.Hom.hom k x) (Arrow.w φ)

/-- The map `coker f → coker g` induced by a commutative square `f ⟶ g`. -/
def cokMap {f g : Arrow Mod} (φ : f ⟶ g) :
    (f.right ⧸ LinearMap.range f.hom.hom) →ₗ[Polynomial ℚ]
      (g.right ⧸ LinearMap.range g.hom.hom) :=
  (LinearMap.range f.hom.hom).mapQ _ φ.right.hom fun _ ⟨x, hx⟩ =>
    ⟨φ.left.hom x, by rw [← hx, w_apply]⟩

/-- The map `ker f × coker f → ker g × coker g` induced by a square `f ⟶ g`. -/
def triMap {f g : Arrow Mod} (φ : f ⟶ g) : tri f.hom ⟶ tri g.hom :=
  ModuleCat.ofHom (LinearMap.prodMap
    ((φ.left.hom.comp (LinearMap.ker f.hom.hom).subtype).codRestrict (LinearMap.ker g.hom.hom)
      fun x => by
        change g.hom.hom (φ.left.hom x.1) = 0
        rw [w_apply, x.2, map_zero])
    (cokMap φ))

/-- `ker f × coker f` as a functor on arrows. -/
def triFunctor : Arrow Mod ⥤ Mod where
  obj f := tri f.hom
  map φ := triMap φ
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun ⟨_, y⟩ => by
    induction y using Submodule.Quotient.induction_on
    rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun ⟨_, y⟩ => by
    induction y using Submodule.Quotient.induction_on
    rfl)

/-- The inclusion `Y → ker f × coker f`, natural in `f`. -/
def triInclTrans : Arrow.rightFunc ⟶ triFunctor where
  app f := triIncl f.hom
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ =>
    Prod.ext (Subtype.ext (map_zero _).symm) rfl)

/-- The projection `ker f × coker f → X`, natural in `f`. -/
def triProjTrans : triFunctor ⟶ Arrow.leftFunc where
  app f := triProj f.hom
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- `id × (−id)` on `ker f × coker f`, the comparison `F(f) → Ω C(f)`. -/
def negCoker (f : Arrow Mod) : tri f.hom ⟶ tri f.hom :=
  ModuleCat.ofHom (LinearMap.prodMap LinearMap.id (-LinearMap.id))

/-- `negCoker` is an involution. -/
theorem negCoker_negCoker (f : Arrow Mod) : negCoker f ≫ negCoker f = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext rfl (neg_neg _))

/-- `negCoker` as a natural transformation `F(f) → Ω C(f)` (with `Ω = 𝟭`). -/
def negCokerTrans : triFunctor ⟶ triFunctor ⋙ 𝟭 _ where
  app := negCoker
  naturality _ _ φ := ModuleCat.hom_ext (LinearMap.ext fun p => Prod.ext rfl
    (show -cokMap φ p.2 = cokMap φ (-p.2) from (map_neg _ _).symm))

/-- A square of stable equivalences induces a stable equivalence of `ker × coker`. -/
theorem tIso_triMap {f g : Arrow Mod} (φ : f ⟶ g) (hl : TIso φ.left) (hr : TIso φ.right) :
    TIso (triMap φ) := by
  refine ⟨fun p hp => ?_, fun q => ?_⟩
  · obtain ⟨⟨a, ha⟩, z⟩ := p
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have h1 : φ.left.hom a = 0 := congrArg Subtype.val (congrArg Prod.fst hp)
    have h2 : φ.right.hom y ∈ LinearMap.range g.hom.hom :=
      (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hp)
    obtain ⟨n, hn⟩ := hl.1 a h1
    obtain ⟨x', hx'⟩ := h2
    obtain ⟨k, x, hx⟩ := hl.2 x'
    obtain ⟨m, hm⟩ := hr.1 (f.hom.hom x - T ^ k • y) (by
      rw [map_sub, map_smul, ← w_apply, hx, map_smul, hx', sub_self])
    rw [smul_sub, sub_eq_zero, ← map_smul, smul_smul, ← pow_add] at hm
    refine ⟨n + (m + k), Prod.ext (Subtype.ext ?_) ?_⟩
    · change T ^ (n + (m + k)) • a = 0
      rw [pow_add, mul_comm, mul_smul, hn, smul_zero]
    · change Submodule.Quotient.mk (T ^ (n + (m + k)) • y) = 0
      rw [pow_add, mul_smul, ← hm, ← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)
  · obtain ⟨⟨b, hb⟩, z⟩ := q
    obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨n, a, ha⟩ := hl.2 b
    obtain ⟨m, hm⟩ := hr.1 (f.hom.hom a) (by
      rw [← w_apply, ha, map_smul, LinearMap.mem_ker.1 hb, smul_zero])
    obtain ⟨k, y, hy⟩ := hr.2 y'
    have hmem : T ^ m • a ∈ LinearMap.ker f.hom.hom := by
      rw [LinearMap.mem_ker, map_smul]; exact hm
    refine ⟨k + (m + n), (T ^ k • ⟨T ^ m • a, hmem⟩,
      T ^ (m + n) • Submodule.Quotient.mk y), Prod.ext (Subtype.ext ?_) ?_⟩
    · change φ.left.hom (T ^ k • T ^ m • a) = T ^ (k + (m + n)) • b
      rw [map_smul, map_smul, ha, smul_smul, smul_smul, ← pow_add, ← pow_add, Nat.add_assoc]
    · change Submodule.Quotient.mk (φ.right.hom (T ^ (m + n) • y)) =
        T ^ (k + (m + n)) • Submodule.Quotient.mk y'
      rw [map_smul, hy, smul_smul, ← pow_add, Nat.add_comm (m + n) k]
      rfl

/-- `T` acts bijectively on `ker f × coker f` when it does on the source and target of `f`. -/
theorem isLocal_tri {X Y : Mod} (f : X ⟶ Y) (hX : IsLocal X) (hY : IsLocal Y) :
    IsLocal (tri f) := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · obtain ⟨⟨a, ha⟩, z⟩ := p
    obtain ⟨⟨b, hb⟩, w⟩ := q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have h1 : T • a = T • b := congrArg Subtype.val (congrArg Prod.fst h)
    have h2 : Submodule.Quotient.mk (p := LinearMap.range f.hom) (T • (y - y')) = 0 := by
      rw [smul_sub, Submodule.Quotient.mk_sub, sub_eq_zero]; exact congrArg Prod.snd h
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 h2
    obtain ⟨x', rfl⟩ := hX.2 x
    have h3 : y - y' = f.hom x' := hY.1 (by
      change T • (y - y') = T • f.hom x'; rw [← map_smul]; exact hx.symm)
    refine Prod.ext (Subtype.ext (hX.1 h1)) ?_
    change Submodule.Quotient.mk y = Submodule.Quotient.mk y'
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, h3]
    exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)
  · obtain ⟨⟨b, hb⟩, w⟩ := q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨a, rfl⟩ := hX.2 b
    obtain ⟨y', rfl⟩ := hY.2 y
    have ha : a ∈ LinearMap.ker f.hom := by
      rw [LinearMap.mem_ker]
      refine hY.1 ?_
      change T • f.hom a = T • 0
      rw [← map_smul, smul_zero]; exact LinearMap.mem_ker.1 hb
    exact ⟨(⟨a, ha⟩, Submodule.Quotient.mk y'), rfl⟩

/-- `ΩY → F(f) → Ω C(f)` is minus the inclusion. -/
theorem triIncl_negCoker (f : Arrow Mod) :
    triIncl f.hom ≫ negCoker f = -triIncl f.hom :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext (Subtype.ext neg_zero.symm) rfl)

/-- The localisation functor commutes with negation of maps. -/
theorem loc_map_neg {X Y : Mod} (h : X ⟶ Y) : loc.map (-h) = -loc.map h :=
  ModuleCat.hom_ext (map_neg (IsLocalizedModule.map Sx (LocalizedModule.mkLinearMap Sx X)
    (LocalizedModule.mkLinearMap Sx Y)) h.hom)

/-- The algebraic setting on `ℚ[T]`-modules with `T` inverted (see the module doc). -/
def awaySetting : SymmetricSpectrum.HomotopySetting.{0} Mod where
  naive _ := und
  stableEquivalence := stableEq
  IsOmegaSpectrum := IsLocal
  hasTwoOutOfThreeProperty := stableEq_hasTwoOutOfThreeProperty
  stableEquivalence_of_isIso_naive f h := by
    have := h 0
    have : IsIso f := isIso_of_reflects_iso f und
    exact tIso_of_bijective f ((ConcreteCategory.isIso_iff_bijective f).1 this)
  Q := loc
  «η» := locη
  isOmegaSpectrum_Q := isLocal_loc
  stableEquivalence_η := tIso_locη
  stableEquivalence_Q {X Y} f hf := tIso_of_comp_left (locη.app X) (loc.map f) (tIso_locη X)
    (by rw [← locη.naturality f]; exact tIso_comp f _ hf (tIso_locη Y))
  isIso_naive _ _ _ f hf hX hY := by
    have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).2 (bijective_of_tIso f hf hX hY)
    infer_instance
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  stableEquivalence_susp _ hf := hf
  stableEquivalence_loop _ hf := hf
  stableEquivalence_unit X := tIso_of_bijective _ ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩
  isOmegaSpectrum_loop h := h
  naiveSusp _ := 𝟙 _
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app _ X := by
    change 𝟙 _ ≫ 𝟙 _ = und.map (𝟙 X)
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  free _ _ := MonoidalCategory.tensorUnit Mod
  freeClass _ _ _ f := f.hom (1 : Polynomial ℚ)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective _ _ X _ x :=
    ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton (Polynomial ℚ) X x),
      one_smul (Polynomial ℚ) (show X from x)⟩
  sphere := MonoidalCategory.tensorUnit Mod
  sphereIso := Iso.refl _
  fiber := triFunctor
  fiberIncl := triInclTrans
  fiberProj := triProjTrans
  exact_naive_fiber _ _ _ f := exact_mk₄ _ _ _ _ (exact_triProj f)
    (exact_triIncl f) (exact_triIncl_triProj f)
  stableEquivalence_fiber_map φ hl hr := tIso_triMap φ hl hr
  isOmegaSpectrum_fiber {f} hX hY := isLocal_tri f.hom hX hY
  cone := triFunctor
  coneIncl := triInclTrans
  coneProj := triProjTrans
  exact_naive_cone _ _ _ f := exact_mk₄ _ _ _ _ (exact_triIncl f)
    (exact_triIncl_triProj f) (exact_triProj f)
  stableEquivalence_cone_map φ hl hr := tIso_triMap φ hl hr
  fiberToLoopCone := negCokerTrans
  stableEquivalence_fiberToLoopCone f := tIso_of_bijective _
    (Function.Involutive.bijective fun p =>
      congrArg (fun k => ModuleCat.Hom.hom k p) (negCoker_negCoker f))
  map_fiberIncl_comp_fiberToLoopCone _ f := by
    change und.map (loc.map (triIncl f.hom ≫ negCoker f)) = -und.map (loc.map (triIncl f.hom))
    rw [triIncl_negCoker, loc_map_neg, Functor.map_neg]
  map_fiberToLoopCone_comp_loop_map_coneProj _ f :=
    congrArg (loc ⋙ und).map (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- The element `T` of the powers of `T`. -/
def sT : Sx := ⟨T, Submonoid.mem_powers T⟩

/-- The map `f = T · − : 𝕊 → 𝕊`. -/
def fT : MonoidalCategory.tensorUnit Mod ⟶ MonoidalCategory.tensorUnit Mod :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton (Polynomial ℚ) _ T)

/-- `f` sends `p` to `p T`. -/
theorem fT_apply (p : Polynomial ℚ) : fT.hom p = p * T := smul_eq_mul p T

/-- `f = T · −` is a stable equivalence: it becomes bijective once `T` is inverted. -/
theorem stableEquivalence_fT : awaySetting.stableEquivalence fT := by
  refine ⟨fun a ha => ⟨0, ?_⟩, fun b => ⟨1, b, ?_⟩⟩
  · have h : (show Polynomial ℚ from a) * T = 0 := (fT_apply a).symm.trans ha
    have h' : (show Polynomial ℚ from a) = 0 :=
      (mul_eq_zero.1 h).resolve_right Polynomial.X_ne_zero
    rw [pow_zero, one_smul]
    exact h'
  · rw [pow_one]
    exact (fT_apply b).trans (mul_comm _ _)

/-- `f = T · −` is not an isomorphism: `1` is not a multiple of `T`. -/
theorem not_isIso_fT : ¬ IsIso fT := fun h => by
  obtain ⟨p, hp⟩ := ((ConcreteCategory.isIso_iff_bijective fT).1 h).2 (1 : Polynomial ℚ)
  have hp' : (p : Polynomial ℚ) * T = 1 := (fT_apply p).symm.trans hp
  exact Polynomial.not_isUnit_X ⟨⟨T, p, (mul_comm T p).trans hp', hp'⟩, rfl⟩

/-- The unit `𝕊 = ℚ[T]`. -/
abbrev U : Mod := MonoidalCategory.tensorUnit Mod

/-- The element `1 ∈ 𝕊`. -/
abbrev one : U := show Polynomial ℚ from 1

/-- The class `T⁻¹ = 1/T` in the localisation of `𝕊`. -/
def zInvL : LocalizedModule Sx U := IsLocalizedModule.mk' (LocalizedModule.mkLinearMap Sx U) one sT

/-- The class `T⁻¹ = 1/T ∈ π₀𝕊 = ℚ[T, T⁻¹]`. -/
def zInv : (awaySetting.trueHomotopy 0).obj U := zInvL

/-- `f` sends `1` to `T · 1`. -/
theorem fT_one : fT.hom one = sT • one := by
  change (1 : Polynomial ℚ) • T = T • (1 : Polynomial ℚ)
  rw [smul_eq_mul, smul_eq_mul, one_mul, mul_one]

/-- `f_*(T⁻¹) = 1`: the class `T⁻¹` is `f_*⁻¹(1)`. -/
theorem fT_zInv : (awaySetting.trueHomotopy 0).map fT zInv =
    (awaySetting.trueHomotopy 0).map (Iso.refl U).hom awaySetting.sphereFundamentalClass := by
  rw [Iso.refl_hom, CategoryTheory.Functor.map_id]
  change IsLocalizedModule.map Sx (LocalizedModule.mkLinearMap Sx U)
    (LocalizedModule.mkLinearMap Sx U) fT.hom zInvL = LocalizedModule.mkLinearMap Sx U one
  rw [zInvL, IsLocalizedModule.map_mk', fT_one, IsLocalizedModule.mk'_cancel]

/-- The class `u/T ∈ π₀R = R[T⁻¹]` of an element `u ∈ R`. -/
def classInv (R : Mod) (u : R) : (awaySetting.trueHomotopy 0).obj R :=
  (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap Sx R) u sT : LocalizedModule Sx R)

/-- `g_*(T⁻¹) = g(1)/T` for every `g : 𝕊 → R`. -/
theorem map_zInv (R : Mod) (g : U ⟶ R) :
    (awaySetting.trueHomotopy 0).map g zInv = classInv R (g.hom one) := by
  change IsLocalizedModule.map Sx (LocalizedModule.mkLinearMap Sx U)
    (LocalizedModule.mkLinearMap Sx R) g.hom zInvL = _
  exact IsLocalizedModule.map_mk' Sx _ _ g.hom one sT

/-- `g_*(1) = c(g(1))` for every `g : 𝕊 → R`: a map from the unit reaches only the image of `c`. -/
theorem map_sphereFundamentalClass (R : Mod) (g : U ⟶ R) :
    (awaySetting.trueHomotopy 0).map g awaySetting.sphereFundamentalClass =
      (awaySetting.comparison 0).app R (g.hom one) := by
  change IsLocalizedModule.map Sx (LocalizedModule.mkLinearMap Sx U)
    (LocalizedModule.mkLinearMap Sx R) g.hom (LocalizedModule.mkLinearMap Sx U one) =
      LocalizedModule.mkLinearMap Sx R (g.hom one)
  exact IsLocalizedModule.map_apply Sx _ _ g.hom one

/-- `f_*` is injective on true groups, so `f_*⁻¹(1)` is the single class `T⁻¹`. -/
theorem eq_zInv (z : (awaySetting.trueHomotopy 0).obj U)
    (hz : (awaySetting.trueHomotopy 0).map fT z =
      (awaySetting.trueHomotopy 0).map fT zInv) : z = zInv := by
  have hb := bijective_of_tIso (loc.map fT)
    (awaySetting.stableEquivalence_Q fT stableEquivalence_fT) (isLocal_loc _) (isLocal_loc _)
  exact hb.1 hz

/-- The map `f = Tⁿ · − : 𝕊 → 𝕊`. -/
def fTn (n : ℕ) : U ⟶ U :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton (Polynomial ℚ) _ (T ^ n))

/-- `Tⁿ · −` sends `p` to `p Tⁿ`. -/
theorem fTn_apply (n : ℕ) (p : Polynomial ℚ) : (fTn n).hom p = p * T ^ n := smul_eq_mul p (T ^ n)

/-- `f = Tⁿ · −` is a stable equivalence: it becomes bijective once `T` is inverted. -/
theorem stableEquivalence_fTn (n : ℕ) : awaySetting.stableEquivalence (fTn n) := by
  refine ⟨fun a ha => ⟨0, ?_⟩, fun b => ⟨n, b, ?_⟩⟩
  · have h : (show Polynomial ℚ from a) * T ^ n = 0 := (fTn_apply n a).symm.trans ha
    have h' : (show Polynomial ℚ from a) = 0 :=
      (mul_eq_zero.1 h).resolve_right (pow_ne_zero n Polynomial.X_ne_zero)
    rw [pow_zero, one_smul]
    exact h'
  · exact (fTn_apply n b).trans (mul_comm _ _)

/-- The element `Tⁿ` of the powers of `T`. -/
def sTn (n : ℕ) : Sx := ⟨T ^ n, n, rfl⟩

/-- `Tⁿ · −` sends `1` to `Tⁿ · 1`. -/
theorem fTn_one (n : ℕ) : (fTn n).hom one = sTn n • one := by
  change (1 : Polynomial ℚ) • T ^ n = T ^ n • (1 : Polynomial ℚ)
  rw [smul_eq_mul, smul_eq_mul, one_mul, mul_one]

/-- The class `u/Tⁿ ∈ π₀R = R[T⁻¹]` of an element `u ∈ R`. -/
def classInvPow (R : Mod) (u : R) (n : ℕ) : (awaySetting.trueHomotopy 0).obj R :=
  (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap Sx R) u (sTn n) : LocalizedModule Sx R)

/-- `f_*(T⁻ⁿ) = 1` for `f = Tⁿ · −`: the class `T⁻ⁿ` is `f_*⁻¹(1)`. -/
theorem fTn_classInvPow (n : ℕ) : (awaySetting.trueHomotopy 0).map (fTn n) (classInvPow U one n) =
    (awaySetting.trueHomotopy 0).map (Iso.refl U).hom awaySetting.sphereFundamentalClass := by
  rw [Iso.refl_hom, CategoryTheory.Functor.map_id]
  change IsLocalizedModule.map Sx (LocalizedModule.mkLinearMap Sx U)
    (LocalizedModule.mkLinearMap Sx U) (fTn n).hom
      (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap Sx U) one (sTn n)) =
    LocalizedModule.mkLinearMap Sx U one
  rw [IsLocalizedModule.map_mk', fTn_one, IsLocalizedModule.mk'_cancel]

/-- `g_*(T⁻ⁿ) = g(1)/Tⁿ` for every `g : 𝕊 → R`. -/
theorem map_classInvPow (R : Mod) (g : U ⟶ R) (n : ℕ) :
    (awaySetting.trueHomotopy 0).map g (classInvPow U one n) = classInvPow R (g.hom one) n := by
  change IsLocalizedModule.map Sx (LocalizedModule.mkLinearMap Sx U)
    (LocalizedModule.mkLinearMap Sx R) g.hom
      (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap Sx U) one (sTn n)) = _
  exact IsLocalizedModule.map_mk' Sx _ _ g.hom one (sTn n)

/-- On a `T`-torsion-free `R`, a class `u/T` with `u` not a multiple of `T` is not in the image
of the comparison map `c : π̂₀R → π₀R`: it is not `g_*(1)` for a map `g : 𝕊 → R`. -/
theorem comparison_ne (R : Mod) (hreg : ∀ (n : ℕ) (r : R), T ^ n • r = 0 → r = 0) (u : R)
    (hu : ∀ r : R, T • r ≠ u) (r : R) :
    (awaySetting.comparison 0).app R r ≠ classInv R u := fun h => by
  change LocalizedModule.mkLinearMap Sx R r =
    IsLocalizedModule.mk' (LocalizedModule.mkLinearMap Sx R) u sT at h
  rw [← IsLocalizedModule.mk'_one Sx, IsLocalizedModule.mk'_eq_mk'_iff] at h
  obtain ⟨⟨_, n, rfl⟩, hs⟩ := h
  rw [one_smul] at hs
  change T ^ n • u = T ^ n • (T • r) at hs
  rw [← sub_eq_zero, ← smul_sub] at hs
  exact hu r (sub_eq_zero.1 (hreg n _ hs)).symm

end Canon.Models.FlatUnitSetting
