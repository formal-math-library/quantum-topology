/-
Homotopies of actions in sets.
-/
import Canon.Models.FurtherTheory.SetCentres.PairMaps
import Canon.Models.FurtherNotions.SetEndomorphisms.Actions

/-!
# Homotopies of actions in sets

## Main results

* `FurtherNotions.SetEndomorphisms.existsUnique_cylinder`: there is exactly one homotopy of actions to
  an action with exactly one element that acts as any given element of the other one.
-/

open CategoryTheory CategoryTheory.Prod SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

variable {K : Type 1} [Category.{0} K] {σ : K ⥤ FinPtd.{1}} {I : Set ((nerve K) _⦋1⦌)} {k₀ : K}
  {Φ Ψ : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd}

variable (K) in
/-- The module colour, with all objects of `K`. -/
abbrev atModule : nerve K ⟶ nerve SmallFamily.{1} ⊗ nerve K :=
  lift (SSet.const (nerveEquiv.symm smallModule)) (𝟙 (nerve K))

/-- Two maps with the same restriction to the module colour have the same functors there. -/
theorem slice_module_eq (hm : atModule K ≫ Φ = atModule K ≫ Ψ) :
    slice Φ (nerveEquiv.symm smallModule) = slice Ψ (nerveEquiv.symm smallModule) := by
  have key : ∀ Φ : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd,
      slice Φ (nerveEquiv.symm smallModule) = functorOfNerveMap (atModule K ≫ Φ) := fun Φ => rfl
  exact (key Φ).trans ((congrArg functorOfNerveMap hm).trans (key Ψ).symm)

/-- The identification of the total sets at the module colour. -/
def moduleMap (hm : atModule K ≫ Φ = atModule K ≫ Ψ) (k : K) :
    (totals Φ).obj (smallModule, k) → (totals Ψ).obj (smallModule, k) :=
  total.map ((eqToHom (slice_module_eq hm)).app k)

/-- The identification is natural. -/
theorem moduleMap_onArrow (hm : atModule K ≫ Φ = atModule K ≫ Ψ) {k l : K} (f : k ⟶ l) (x) :
    moduleMap hm l (onArrow (totals Φ) smallModule f x) =
      onArrow (totals Ψ) smallModule f (moduleMap hm k x) := by
  have e : ∀ Φ : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd,
      onArrow (totals Φ) smallModule f =
        total.map ((slice Φ (nerveEquiv.symm smallModule)).map f) :=
    fun Φ => congrArg (fun e => total.map (pairMap Φ e f)) (nerve.edgeMk_id smallModule)
  rw [e, e]
  exact ConcreteCategory.congr_hom
    ((Functor.whiskerRight (eqToHom (slice_module_eq hm)) total).naturality f) x

/-- The members of the values of an action on nonempty sets are not empty. -/
theorem nonempty_mem (h : IsSplit (totals Φ))
    (hne : ∀ k, Nonempty ((totals Φ).obj (smallModule, k))) (t) (k : K) (i) :
    Nonempty (((slice Φ t).obj k).mem i) := by
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective t
  have : Nonempty ((totals Φ).obj (s, k)) := by
    obtain ⟨r, hr, ⟨e⟩⟩ := SmallFamily.exists_iso_standard s
    obtain rfl | rfl | rfl | rfl := hr
    · exact (h.nonempty k).map (onFamily (totals Φ) k e.hom)
    · exact (h.nonempty k).map (onFamily (totals Φ) k (SmallFamily.unit ≫ e.hom))
    · exact (hne k).map (onFamily (totals Φ) k e.hom)
    · exact (hne k).map (onFamily (totals Φ) k (SmallFamily.insertUnit ≫ e.hom))
  exact this.map fun x => x i

/-- The members of the values of an action are detected. -/
theorem detects (hK : IsPointed σ I k₀)
    (hΦ : Φ ≫ TypeProd.proj = smashProj smallEnvelope (nerveMap σ))
    (h : IsPointedAction TypeProd.proj I Set.univ Φ) (t) (k : K) (i) : Detects Φ t k i := by
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective t
  refine exists_detects hΦ _ k (fun a b => ?_) i
  obtain ⟨s', g, hs, hg, hgc⟩ := exists_keepSmall s a
  obtain ⟨k', f, hf, hk, hfb⟩ := hK.exists_keep k b
  refine ⟨nerveEquiv.symm s', nerve.edgeMk g, k', f, hs, hk, fun a' => ?_, hfb,
    isCoCartesianEdge_pair h hgc hf⟩
  exact (congrArg (fun φ : Fin _ → Option (Fin _) => φ a' ≠ none)
    (indexMap_smallEnvelope g)).to_iff.trans (hg a')

/-- A homotopy that is constant at the module colour gives the identification there. -/
theorem totalsMap_module (hm : atModule K ≫ Φ = atModule K ≫ Ψ)
    {H : (nerve SmallFamily.{1} ⊗ nerve K) ⊗ Δ[1] ⟶ nerve TypeProd} (h₀ : ι₀ ≫ H = Φ)
    (h₁ : ι₁ ≫ H = Ψ) (h : atModule K ▷ Δ[1] ≫ H = fst _ _ ≫ atModule K ≫ Φ) (k : K) :
    (totalsMap h₀ h₁).app (smallModule, k) = ↾moduleMap hm k := by
  obtain ⟨e, he⟩ := homEquiv_eq_eqToHom
    (componentEdge H h₀ h₁ (nerveEquiv.symm smallModule, nerveEquiv.symm k)) ((congrArg
      (fun φ : nerve K ⊗ Δ[1] ⟶ nerve TypeProd => φ.app _ ((nerve K).σ 0 (nerveEquiv.symm k),
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})))) h).trans (σ_naturality_apply (atModule K ≫ Φ) 0 _))
  exact congrArg total.map (he.trans (eqToHom_app (slice_module_eq hm) k).symm)

/-- **There is exactly one homotopy of actions to an action with exactly one element that acts as
any given element of the other one.** -/
theorem existsUnique_cylinder (hK : IsPointed σ I k₀) (hk₀ : Limits.IsInitial k₀)
    (hΦ : Φ ≫ TypeProd.proj = smashProj smallEnvelope (nerveMap σ))
    (hΨ : Ψ ≫ TypeProd.proj = smashProj smallEnvelope (nerveMap σ))
    (cΦ : IsPointedAction TypeProd.proj I Set.univ Φ)
    (cΨ : IsPointedAction TypeProd.proj I Set.univ Ψ) (hm : atModule K ≫ Φ = atModule K ≫ Ψ)
    (hne : ∀ k, Nonempty ((totals Φ).obj (smallModule, k)))
    (h : ∀ w, ∃! u, ActsAs (moduleMap hm k₀) u w) :
    ∃! H : (nerve SmallFamily.{1} ⊗ nerve K) ⊗ Δ[1] ⟶ nerve TypeProd,
      (ι₀ ≫ H = Φ ∧ ι₁ ≫ H = Ψ) ∧ H ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj ∧
        atModule K ▷ Δ[1] ≫ H = fst _ _ ≫ atModule K ≫ Φ := by
  have aΦ := isAction_totals hK hΦ cΦ hk₀
  have aΨ := isAction_totals hK hΨ cΨ hk₀
  have ne := nonempty_mem aΦ.toIsSplit hne
  obtain ⟨θ, hθ, hu⟩ := aΦ.existsUnique_hom aΨ (fun k => hk₀.to k) (fun f => hk₀.hom_ext f _)
    (moduleMap hm) (moduleMap_onArrow hm) h
  obtain ⟨H, h₀, h₁, hH, hc⟩ := exists_cylinder (hΦ.trans hΨ.symm) (detects hK hΨ cΨ) ne θ
  have hH' : atModule K ▷ Δ[1] ≫ H = fst _ _ ≫ atModule K ≫ Φ := by
    refine cylinder_hom_ext ?_ ?_ fun x => ?_
    · exact congrArg (atModule K ≫ ·) h₀
    · exact (congrArg (atModule K ≫ ·) h₁).trans hm.symm
    · obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective x
      obtain ⟨i, hi⟩ :=
        index_componentEdge h₀ h₁ hH (nerveEquiv.symm smallModule, nerveEquiv.symm k)
      have he := eqToHom_app (slice_module_eq hm) k
      have key : nerve.homEquiv (componentEdge H h₀ h₁
          (nerveEquiv.symm smallModule, nerveEquiv.symm k)) =
            (eqToHom (slice_module_eq hm)).app k :=
        hom_ext_total (ne _ k) (hi.trans ((congrArg TypeProd.index.map he).trans
          (eqToHom_map _ _)).symm) ((hc smallModule k).trans (hθ k))
      exact (edge_eq_of_homEquiv _ _ (key.trans he)).trans
        (σ_naturality_apply (atModule K ≫ Φ) 0 _).symm
  exact ⟨H, ⟨⟨h₀, h₁⟩, hH, hH'⟩, fun H' ⟨⟨h₀', h₁'⟩, hp, hm'⟩ =>
    cylinder_ext ne h₀' h₁' h₀ h₁ hp hH ((hu _ (totalsMap_module hm h₀' h₁' hm')).trans
      (hu _ (totalsMap_module hm h₀ h₁ hH')).symm)⟩

/-! ### Elements that act through a map -/

/-- The total set at the module colour, which is that of the family `C`. -/
def ofModule {Φ : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd} {C : TypeProd}
    (h : nerveEquiv (Φ.app (op ⦋0⦌) (nerveEquiv.symm smallModule, nerveEquiv.symm k₀)) = C) :
    (totals Φ).obj (smallModule, k₀) → total.obj C :=
  total.map (eqToHom h)

/-- The identification of the total sets is a bijection. -/
theorem bijective_ofModule {Φ : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd} {C : TypeProd}
    (h : nerveEquiv (Φ.app (op ⦋0⦌) (nerveEquiv.symm smallModule, nerveEquiv.symm k₀)) = C) :
    Function.Bijective (ofModule h) :=
  (isIso_iff_bijective _).1 (inferInstance : IsIso (total.map (eqToHom h)))

/-- An element of an action in sets *acts through* the map `α` of the total set at the module
colour, which is that of the family `C`. -/
def ActsThrough {Φ : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd} {C : TypeProd}
    (h : nerveEquiv (Φ.app (op ⦋0⦌) (nerveEquiv.symm smallModule, nerveEquiv.symm k₀)) = C)
    (u : (totals Φ).obj (SmallFamily.algebra, k₀)) (α : total.obj C → total.obj C) : Prop :=
  ∀ x, onFamily _ k₀ SmallFamily.toAlgebra x = u →
    ofModule h (onFamily (totals Φ) k₀ SmallFamily.action x) =
      α (ofModule h (onFamily (totals Φ) k₀ SmallFamily.projection x))

/-- An element of an action in sets acts through a map. -/
theorem exists_actsThrough {C : TypeProd}
    (h : nerveEquiv (Φ.app (op ⦋0⦌) (nerveEquiv.symm smallModule, nerveEquiv.symm k₀)) = C)
    (hΦ : IsSplit (totals Φ)) (w) : ∃ α, ActsThrough h w α := by
  choose r hr using (bijective_ofModule h).2
  choose x hx using fun m => (hΦ.bijective k₀).2 (w, r m)
  refine ⟨fun m => ofModule h (onFamily _ k₀ SmallFamily.action (x m)), fun y hy => ?_⟩
  refine congrArg (fun y => ofModule h (onFamily _ k₀ SmallFamily.action y))
    (hΦ.pair_ext (hy.trans (congrArg Prod.fst (hx _)).symm) ?_)
  exact ((bijective_ofModule h).1 (hr _)).symm.trans (congrArg Prod.snd (hx _)).symm

/-- An element of an action acts as one of another action if both act through the same map. -/
theorem actsAs_iff {C : TypeProd}
    (h : nerveEquiv (Φ.app (op ⦋0⦌) (nerveEquiv.symm smallModule, nerveEquiv.symm k₀)) = C)
    (h' : nerveEquiv (Ψ.app (op ⦋0⦌) (nerveEquiv.symm smallModule, nerveEquiv.symm k₀)) = C)
    (hΦ : IsSplit (totals Φ)) (hm : atModule K ≫ Φ = atModule K ≫ Ψ) {w α}
    (hw : ActsThrough h w α) (u) : ActsAs (moduleMap hm k₀) u w ↔ ActsThrough h' u α := by
  have hβ (m) : ofModule h' (moduleMap hm k₀ m) = ofModule h m := by
    refine (total.map_comp_apply _ _ m).symm.trans (congrArg (fun f => total.map f m) ?_)
    exact (congrArg (· ≫ _) (eqToHom_app _ _)).trans (eqToHom_trans _ _)
  refine ⟨fun H y hy => ?_, fun H x y hx hy hxy => ?_⟩
  · obtain ⟨m, hm'⟩ := (bijective_ofModule h).2
      (ofModule h' (onFamily _ k₀ SmallFamily.projection y))
    obtain ⟨x, hx⟩ := (hΦ.bijective k₀).2 (w, m)
    have hx₁ := congrArg Prod.fst hx
    have hx₂ := congrArg Prod.snd hx
    have := H x y hx₁ hy ((bijective_ofModule h').1 (by rw [hβ, ← hm']; exact congrArg _ hx₂.symm))
    rw [this, hβ, hw x hx₁, ← hm']
    exact congrArg (fun m => α (ofModule h m)) hx₂
  · refine (bijective_ofModule h').1 ?_
    rw [H y hy, hxy, hβ, hβ, hw x hx]

end FurtherNotions.SetEndomorphisms

end
