import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Irreducible

/-!
# Étale sheaves on the spectrum of a separably closed field

Every étale scheme over the spectrum of a separably closed field is covered by its rational points,
so every sheaf of modules there is constant.

## Main result

* `RefinedNotions.StratifiedComplexes.isEquivalence_const`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

noncomputable section

namespace RefinedNotions.StratifiedComplexes

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω] {R : Type u} [CommRing R]

variable {Ω} in
/-- Every point of an étale scheme over a separably closed field is rational. -/
theorem exists_rational_point {V : (Spec (.of Ω)).Etale} (x : V.left) :
    ∃ (l : ⊤_ (Spec (.of Ω)).Etale ⟶ V) (y : (⊤_ (Spec (.of Ω)).Etale).left), l.left y = x := by
  obtain ⟨l, hl, hx⟩ := exists_fac_of_etale_of_isSepClosed V.hom (𝟙 (Spec (.of Ω))) x
    (@Subsingleton.elim (Spec (.of Ω)) _ _ _)
  refine ⟨MorphismProperty.Over.homMk ((⊤_ (Spec (.of Ω)).Etale).hom ≫ l)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl).trans (Category.comp_id _))),
    (terminal.from (Etale.mk (𝟙 (Spec (.of Ω))))).left (default : Spec (.of Ω)), ?_⟩
  exact (congrArg l (@Subsingleton.elim (Spec (.of Ω)) _ _ _)).trans hx

/-- A map of sheaves that is an isomorphism on global sections is an isomorphism. -/
theorem isIso_of_isIso_app {F G : Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} R)}
    (f : F ⟶ G) [h : IsIso (f.hom.app (op (⊤_ _)))] : IsIso f := by
  have hf := (ConcreteCategory.isIso_iff_bijective _).1 h
  have : Mono f := by
    refine (sheafToPresheaf _ _).mono_of_mono_map ((NatTrans.mono_iff_mono_app _).2 fun V =>
      (ModuleCat.mono_iff_injective _).2 fun a b hab => section_ext fun x => ?_)
    obtain ⟨l, y, hy⟩ := exists_rational_point x
    refine ⟨_, l, hf.1 ?_, y, hy⟩
    exact (ConcreteCategory.congr_hom (f.hom.naturality l.op) a).trans
      ((congrArg (G.obj.map l.op) hab).trans
        (ConcreteCategory.congr_hom (f.hom.naturality l.op) b).symm)
  have : Epi f := (Sheaf.isLocallySurjective_iff_epi' (A := ModuleCat.{u} R) f).1
    ⟨fun {V} t => (ComplementaryLemmas.mem_smallEtaleTopology_iff _).2 fun x =>
      let ⟨l, y, hy⟩ := exists_rational_point x
      ⟨_, l, hf.2 _, y, hy⟩⟩
  exact isIso_of_mono_of_epi f

variable (R) in
/-- The sheaves of modules on the spectrum of a separably closed field are the modules. -/
instance isEquivalence_const : (const Ω R).IsEquivalence where
  essSurj := ⟨fun F => by
    let adj := constantSheafAdj (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} R)
      terminalIsTerminal
    have h := adj.right_triangle_components F
    have : IsIso (adj.counit.app F) := by
      have : IsIso ((adj.counit.app F).hom.app (op (⊤_ _))) := IsIso.of_isIso_fac_left h
      exact isIso_of_isIso_app Ω _
    exact ⟨_, ⟨asIso (adj.counit.app F)⟩⟩⟩

end RefinedNotions.StratifiedComplexes
