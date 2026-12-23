import Canon.Lemmas.FurtherTheory.SetCentres.CoCartesianPoints
import Canon.Lemmas.FurtherTheory.SetCentres.FullActions
import Canon.Lemmas.FurtherTheory.SetCentres.KeepMember
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Models.FurtherTheory.SetCentres.PointMaps

/-!
# Actions in sets as functors of two variables

An action on an algebra over the little `0`-cubes in sets is a functor of two variables, families
of colours of left modules and families of points.  If the algebra part acts on the set of the
algebra by all maps, there is exactly one map to it from every action on the same algebra.

## Main definitions and results

* `FurtherTheory.SetCentres.IsPairing Φ`: `Φ` is symmetric monoidal in each variable.
* `FurtherTheory.SetCentres.colours Φ K`: the functor of families of colours.
* `FurtherTheory.SetCentres.exists_pairing_map`, `FurtherTheory.SetCentres.pairing_map_unique`: the
  map exists and is unique.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

variable (Φ Ψ : nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd)

/-- A map of two variables to the families of sets that is symmetric monoidal in each. -/
structure IsPairing : Prop where
  /-- It lies over the smash product. -/
  over : Φ ≫ TypeProd.proj = smashProj moduleEnvelope (nerveMap (RectFam.index 0))
  /-- It sends pairs of coCartesian morphisms to coCartesian ones. -/
  coCartesian {c c' : ModuleFamily.{1}} (f : c ⟶ c') {K K' : RectFam.{1} 0} (g : K ⟶ K') :
    moduleCoCartesian f → rectCoCartesian 0 g →
      IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge (nerve.edgeMk f) g).edge)

/-- The values at a family of points, as a functor of families of colours. -/
def colours (K : RectFam.{1} 0) : ModuleFamily.{1} ⥤ TypeProd where
  obj c := (slice Φ (nerveEquiv.symm c)).obj K
  map f := (sliceMap Φ (nerve.edgeMk f)).app K
  map_id c := by
    exact (congrArg (fun e => (sliceMap Φ e).app K) (nerve.edgeMk_id c)).trans
      (congrArg (fun φ => φ.app K) (sliceMap_id Φ (nerveEquiv.symm c)))
  map_comp {c c' c''} f g := by
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact congrArg (fun φ => φ.app K) (sliceMap_comp Φ s).symm

/-- The transformation of functors of families of colours at a morphism of families of points. -/
def coloursMap {K K' : RectFam.{1} 0} (g : K ⟶ K') : colours Φ K ⟶ colours Φ K' where
  app c := (slice Φ (nerveEquiv.symm c)).map g
  naturality _ _ f := ((sliceMap Φ (nerve.edgeMk f)).naturality g).symm

variable {Φ Ψ}

/-- Identities of families of unions of cubes are coCartesian. -/
theorem rectCoCartesian_id (n : ℕ) (K : RectFam.{1} n) : rectCoCartesian n (𝟙 K) := by
  have h : (rectNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 K)) =
      (cubeFamilies.{1} n : SSet.{1}).σ 0 ((rectNerve n).app (op ⦋0⦌) (ComposableArrows.mk₀ K)) :=
    (congrArg ((rectNerve n).app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq K).symm).trans
      (σ_naturality_apply _ 0 _)
  exact (congrArg (IsCoCartesianEdge (cubeFamilies.proj.{1} n)) h).mpr
    (isCoCartesianEdge_σ_zero (isCoCartesianFibration_cubeFamilies n).1 _)

/-- The total sets of the values at a family of points are Segal. -/
theorem IsPairing.isSegal_colours (h : IsPairing Φ) (K : RectFam.{1} 0) :
    IsSegal ModuleFamily.indexFunctor moduleCoCartesian (colours Φ K ⋙ total) := by
  obtain ⟨P, hP⟩ := exists_pairIndex h.over
  intro κ X Y f hf hi
  refine bijective_total (fun k => (colours Φ K).map (f k)) (fun k =>
    bijective_pairMap (h.coCartesian (f k) (𝟙 K) (hf k) (rectCoCartesian_id 0 K))) fun i => ?_
  obtain ⟨k, hk, hu⟩ := hi (P (nerveEquiv.symm X) K i).1
  have e : ∀ k, indexMap moduleEnvelope (nerve.edgeMk (f k)) =
      ModuleFamily.indexFunctor.map (f k) := fun k =>
    nerve.homEquiv_edgeMk_map_nerveMap (f k) ModuleFamily.indexFunctor
  refine ⟨k, (hP (nerve.edgeMk (f k)) (𝟙 K) i).2 ⟨?_, ?_⟩, fun l hl => hu l ?_⟩
  · exact (congrArg (fun φ : Fin _ → Option (Fin _) => φ _ ≠ none) (e k)).mpr hk
  · exact (congrArg (fun φ : Fin _ → Option (Fin _) => φ _ ≠ none)
      ((RectFam.index 0).map_id K)).mpr (Option.some_ne_none _)
  · exact (congrArg (fun φ : Fin _ → Option (Fin _) => φ _ ≠ none) (e l)).mp
      ((hP (nerve.edgeMk (f l)) (𝟙 K) i).1 hl).1

/-- Two maps with the same restriction to the module colour have the same functors there. -/
theorem slice_module_eq (hm : moduleInclusion (nerve (RectFam.{1} 0)) ≫ Φ =
    moduleInclusion (nerve (RectFam.{1} 0)) ≫ Ψ) :
    slice Φ (nerveEquiv.symm ModuleFamily.module) =
      slice Ψ (nerveEquiv.symm ModuleFamily.module) := by
  have key : ∀ Φ : nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd,
      slice Φ (nerveEquiv.symm ModuleFamily.module) =
        functorOfNerveMap (moduleInclusion (nerve (RectFam.{1} 0)) ≫ Φ) := fun Φ => rfl
  exact (key Φ).trans ((congrArg functorOfNerveMap hm).trans (key Ψ).symm)

/-- At a family of colours, coCartesian morphisms of families of points go to coCartesian ones. -/
theorem IsPairing.coCartesian_id (h : IsPairing Φ) (s : (nerve ModuleFamily.{1}) _⦋0⦌)
    {K K' : RectFam.{1} 0} (g : K ⟶ K') (hg : rectCoCartesian 0 g) :
    IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge (Edge.id s) g).edge) := by
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective s
  have h' : moduleCoCartesian (𝟙 c) := (congrArg (fun e => IsCoCartesianEdge moduleEnvelope
    (Edge.edge e)) (nerve.edgeMk_id c)).mpr (isCoCartesianEdge_nerveMap_id _ _)
  exact (congrArg (fun e => IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge e g).edge))
    (nerve.edgeMk_id c)).mp (h.coCartesian (𝟙 c) g h' hg)

/-- Every member of a value is detected. -/
theorem IsPairing.detects (h : IsPairing Φ) (s : (nerve ModuleFamily.{1}) _⦋0⦌) (K : RectFam.{1} 0)
    (i) : Detects Φ s K i := by
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective s
  refine exists_detects h.over _ K (fun a b => ?_) i
  obtain ⟨c', f, hc, hf, hfc⟩ := exists_keepColours c a
  obtain ⟨K', g, hK, hg, hgc⟩ := exists_keepMember K b
  refine ⟨nerveEquiv.symm c', nerve.edgeMk f, K', g, hc, hK, fun a' => ?_, hg,
    h.coCartesian f g hfc hgc⟩
  exact (congrArg (fun φ : Fin _ → Option (Fin _) => φ a' ≠ none)
    (nerve.homEquiv_edgeMk_map_nerveMap f ModuleFamily.indexFunctor)).to_iff.trans (hf a')

/-- The total sets at the family without members have one element. -/
theorem IsPairing.subsingleton_noPoint (h : IsPairing Φ) (c : ModuleFamily.{1}) :
    Subsingleton ((colours Φ noPoint ⋙ total).obj c) := by
  obtain ⟨P, -⟩ := exists_pairIndex h.over
  exact ⟨fun x y => funext fun i => (P (nerveEquiv.symm c) noPoint i).2.elim0⟩

/-- The family of colours without members. -/
abbrev noColour : ModuleFamily.{1} := pointFamily (leftModuleOperad.Pair.mk 0 ∅)

/-- The total sets at the family of colours without members have one element. -/
theorem IsPairing.subsingleton_noColour (h : IsPairing Φ) (K : RectFam.{1} 0) :
    Subsingleton ((colours Φ K ⋙ total).obj noColour) := by
  obtain ⟨P, -⟩ := exists_pairIndex h.over
  exact ⟨fun x y => funext fun i => (P (nerveEquiv.symm noColour) K i).1.elim0⟩

/-- The unit of the algebra, out of the family without members. -/
theorem nonempty_unit : Nonempty (noColour ⟶ ModuleFamily.algebra) := by
  obtain ⟨f, -⟩ := exists_hom_fibre (S := leftModuleOperad.Pair.mk 0 ∅)
    (Y := ModuleFamily.algebra.{1}) (fun _ => []) (fun _ => List.nodup_nil)
    (fun _ _ _ h => absurd h List.not_mem_nil) (fun _ h => absurd h (Set.notMem_empty _))
    fun _ h => absurd h (Set.notMem_empty _)
  exact ⟨f⟩

/-- A natural map of the total sets at one point that preserves the base points at the module
colour preserves them everywhere: at the algebra colour the base point is the unit. -/
theorem IsPairing.map_base (hΦ : IsPairing Φ) (hΨ : IsPairing Ψ)
    (t : colours Φ onePoint ⋙ total ⟶ colours Ψ onePoint ⋙ total) (f : noPoint ⟶ onePoint)
    (h : ∀ x x', t.app ModuleFamily.module
      (total.map ((coloursMap Φ f).app ModuleFamily.module) x) =
        total.map ((coloursMap Ψ f).app ModuleFamily.module) x') (c : ModuleFamily.{1}) (x x') :
    t.app c (total.map ((coloursMap Φ f).app c) x) = total.map ((coloursMap Ψ f).app c) x' := by
  have hs := hΨ.subsingleton_noPoint
  have hn : ∀ c, Nonempty ((colours Ψ noPoint ⋙ total).obj c) := fun c =>
    nonempty_total_noPoint hΨ.over (nerveEquiv.symm c)
  let ε : colours Φ noPoint ⋙ total ⟶ colours Ψ noPoint ⋙ total :=
    { app := fun c => ↾fun _ => (hn c).some
      naturality := fun c c' g => ConcreteCategory.hom_ext _ _ fun _ => (hs c').elim _ _ }
  have key : Functor.whiskerRight (coloursMap Φ f) total ≫ t =
      ε ≫ Functor.whiskerRight (coloursMap Ψ f) total := by
    refine hom_ext_of_colours (hΦ.isSegal_colours noPoint) (hΨ.isSegal_colours onePoint)
      (ConcreteCategory.hom_ext _ _ fun y => ?_) (ConcreteCategory.hom_ext _ _ fun y => h y _)
    obtain ⟨g⟩ := nonempty_unit
    obtain ⟨y₀⟩ := nonempty_total_noPoint hΦ.over (nerveEquiv.symm noColour)
    obtain rfl : (colours Φ noPoint ⋙ total).map g y₀ = y :=
      (hΦ.subsingleton_noPoint ModuleFamily.algebra).elim _ _
    have hτ : ∀ τ : colours Φ noPoint ⋙ total ⟶ colours Ψ onePoint ⋙ total,
        τ.app _ ((colours Φ noPoint ⋙ total).map g y₀) =
          (colours Ψ onePoint ⋙ total).map g (τ.app noColour y₀) := fun τ =>
      NatTrans.naturality_apply τ g y₀
    exact (hτ _).trans ((congrArg _ ((hΨ.subsingleton_noColour onePoint).elim _ _)).trans
      (hτ _).symm)
  have h₁ := ConcreteCategory.congr_hom (congrArg
    (fun τ : colours Φ noPoint ⋙ total ⟶ colours Ψ onePoint ⋙ total => τ.app c) key) x
  exact h₁.trans (congrArg (total.map ((coloursMap Ψ f).app c)) ((hs c).elim _ _))

/-- An edge of a nerve whose morphism is an equality is degenerate. -/
theorem edge_eq_of_homEquiv {D : Type 1} [Category.{0} D] {a b : (nerve D) _⦋0⦌}
    (e : (nerve D).Edge a b) (h : nerveEquiv a = nerveEquiv b) (he : nerve.homEquiv e = eqToHom h) :
    e.edge = (nerve D).σ 0 a := by
  obtain rfl : a = b := nerveEquiv.injective h
  exact congrArg Edge.edge (nerve.homEquiv.injective (he.trans (nerve.homEquiv_id a).symm) :
    e = Edge.id a)

/-- To an action by all maps there is a map from every action on the same algebra. -/
theorem exists_pairing_map (hΦ : IsPairing Φ) (hΨ : IsPairing Ψ)
    (hm : moduleInclusion (nerve (RectFam.{1} 0)) ≫ Φ =
      moduleInclusion (nerve (RectFam.{1} 0)) ≫ Ψ)
    (ha : ActsByAll (colours Ψ onePoint ⋙ total)) :
    ∃ H : (nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0)) ⊗ Δ[1] ⟶ nerve TypeProd,
      ι₀ ≫ H = Φ ∧ ι₁ ≫ H = Ψ ∧ H ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj ∧
        (moduleInclusion (nerve (RectFam.{1} 0)) ▷ Δ[1]) ≫ H =
          fst _ _ ≫ moduleInclusion (nerve (RectFam.{1} 0)) ≫ Φ := by
  let e := eqToIso (slice_module_eq hm)
  let v : (colours Φ onePoint ⋙ total).obj ModuleFamily.module ⟶
      (colours Ψ onePoint ⋙ total).obj ModuleFamily.module := total.map (e.hom.app onePoint)
  have hv : Function.Bijective v := by
    have : IsIso v := inferInstanceAs (IsIso (total.map (e.hom.app onePoint)))
    exact (isIso_iff_bijective v).1 this
  obtain ⟨t, ht⟩ := ha.exists_hom (hΦ.isSegal_colours onePoint) (hΨ.isSegal_colours onePoint) v hv
  have hb : ∀ (f : noPoint ⟶ onePoint) (c : ModuleFamily.{1}) (x x'),
      t.app c (total.map ((coloursMap Φ f).app c) x) = total.map ((coloursMap Ψ f).app c) x' := by
    intro f
    refine hΦ.map_base hΨ t f fun x x' => ?_
    refine (congrArg (fun φ : (colours Φ onePoint ⋙ total).obj ModuleFamily.module ⟶
      (colours Ψ onePoint ⋙ total).obj ModuleFamily.module => φ
        (total.map ((coloursMap Φ f).app ModuleFamily.module) x)) ht).trans ?_
    have he := ConcreteCategory.congr_hom ((Functor.whiskerRight e.hom total).naturality f) x
    exact he.trans (congrArg (total.map ((coloursMap Ψ f).app ModuleFamily.module))
      ((hΨ.subsingleton_noPoint ModuleFamily.module).elim _ _))
  let u : ∀ s : (nerve ModuleFamily.{1}) _⦋0⦌,
      total.obj ((slice Φ s).obj onePoint) ⟶ total.obj ((slice Ψ s).obj onePoint) :=
    Equiv.piCongrLeft (fun s : (nerve ModuleFamily.{1}) _⦋0⦌ =>
      total.obj ((slice Φ s).obj onePoint) ⟶ total.obj ((slice Ψ s).obj onePoint))
        nerveEquiv.symm fun c => t.app c
  have hu : ∀ c, u (nerveEquiv.symm c) = t.app c := fun c => Equiv.piCongrLeft_apply_apply _ _ _ c
  obtain ⟨H, h₀, h₁, hH, θ, hθ, hc⟩ := exists_cylinder_of_point hΦ.over hΨ.over
    hΦ.coCartesian_id hΨ.coCartesian_id hΨ.detects u (fun {s s'} f => by
      obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective s
      obtain ⟨c', rfl⟩ := nerveEquiv.symm.surjective s'
      obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
      exact (congrArg (_ ≫ ·) (hu c')).trans ((t.naturality f).trans
        (congrArg (· ≫ _) (hu c)).symm)) fun s f x x' => by
      obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective s
      exact (congrArg (fun φ : total.obj ((slice Φ (nerveEquiv.symm c)).obj onePoint) ⟶
        total.obj ((slice Ψ (nerveEquiv.symm c)).obj onePoint) => φ
          (total.map ((coloursMap Φ f).app c) x)) (hu c)).trans (hb f c x x')
  refine ⟨H, h₀, h₁, hH, cylinder_hom_ext ?_ ?_ fun x => ?_⟩
  · exact congrArg (moduleInclusion (nerve (RectFam.{1} 0)) ≫ ·) h₀
  · exact (congrArg (moduleInclusion (nerve (RectFam.{1} 0)) ≫ ·) h₁).trans hm.symm
  · obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective x
    have hθe : θ (nerveEquiv.symm ModuleFamily.module) = Functor.whiskerRight e.hom total :=
      hom_ext_of_point
        (isSegal_slice hΦ.over (rectCoCartesian 0) _ (hΦ.coCartesian_id _))
        (isSegal_slice hΨ.over (rectCoCartesian 0) _ (hΨ.coCartesian_id _))
        ((hθ _).trans ((hu ModuleFamily.module).trans ht))
    obtain ⟨hi, hi'⟩ := index_componentEdge h₀ h₁ hH (nerveEquiv.symm ModuleFamily.module,
      nerveEquiv.symm K)
    have he : e.hom.app K = eqToHom (congrArg (fun F => F.obj K) (slice_module_eq hm)) :=
      eqToHom_app (slice_module_eq hm) K
    have key : nerve.homEquiv (componentEdge H h₀ h₁
        (nerveEquiv.symm ModuleFamily.module, nerveEquiv.symm K)) = e.hom.app K :=
      hom_ext_total (nonempty_mem hΦ.over _ K)
        (hi'.trans (((congrArg TypeProd.index.map he).trans (eqToHom_map _ _)).symm))
        ((hc _ K).trans (congrArg (fun τ => τ.app K) hθe))
    exact (edge_eq_of_homEquiv _ _ (key.trans he)).trans
      (σ_naturality_apply (moduleInclusion (nerve (RectFam.{1} 0)) ≫ Φ) 0 _).symm

/-- The map to an action by all maps is unique. -/
theorem pairing_map_unique (hΦ : IsPairing Φ) (hΨ : IsPairing Ψ)
    (ha : ActsByAll (colours Ψ onePoint ⋙ total))
    {H H' : (nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0)) ⊗ Δ[1] ⟶ nerve TypeProd}
    (h₀ : ι₀ ≫ H = Φ) (h₁ : ι₁ ≫ H = Ψ) (h₀' : ι₀ ≫ H' = Φ) (h₁' : ι₁ ≫ H' = Ψ)
    (hH : H ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj)
    (hH' : H' ≫ TypeProd.proj = fst _ _ ≫ Φ ≫ TypeProd.proj)
    (hm : (moduleInclusion (nerve (RectFam.{1} 0)) ▷ Δ[1]) ≫ H =
      fst _ _ ≫ moduleInclusion (nerve (RectFam.{1} 0)) ≫ Φ)
    (hm' : (moduleInclusion (nerve (RectFam.{1} 0)) ▷ Δ[1]) ≫ H' =
      fst _ _ ≫ moduleInclusion (nerve (RectFam.{1} 0)) ≫ Φ) : H = H' := by
  refine cylinder_ext_of_point hΦ.over hΨ.over hΦ.coCartesian_id hΨ.coCartesian_id h₀ h₁ h₀' h₁'
    hH hH' fun s => ?_
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective s
  let θ : ∀ {H : (nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0)) ⊗ Δ[1] ⟶ nerve TypeProd}
      (_ : ι₀ ≫ H = Φ) (_ : ι₁ ≫ H = Ψ), colours Φ onePoint ⋙ total ⟶ colours Ψ onePoint ⋙ total :=
    fun {H} h₀ h₁ =>
      { app := fun c => total.map (nerve.homEquiv
          (componentEdge H h₀ h₁ (nerveEquiv.symm c, nerveEquiv.symm onePoint)))
        naturality := fun c c' f => (total.map_comp _ _).symm.trans
          ((congrArg total.map (homEquiv_map_comp_componentEdge H h₀ h₁
            (pairEdge (nerve.edgeMk f) (𝟙 onePoint)))).trans (total.map_comp _ _)) }
  have key : ∀ {H : (nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0)) ⊗ Δ[1] ⟶ nerve TypeProd}
      (h₀ : ι₀ ≫ H = Φ) (h₁ : ι₁ ≫ H = Ψ)
      (_ : (moduleInclusion (nerve (RectFam.{1} 0)) ▷ Δ[1]) ≫ H =
        fst _ _ ≫ moduleInclusion (nerve (RectFam.{1} 0)) ≫ Φ),
      ∃ h, nerve.homEquiv (componentEdge H h₀ h₁
        (nerveEquiv.symm ModuleFamily.module, nerveEquiv.symm onePoint)) = eqToHom h :=
    fun h₀ h₁ hm => homEquiv_eq_eqToHom _ ((congrArg
      (fun φ : nerve (RectFam.{1} 0) ⊗ Δ[1] ⟶ nerve TypeProd =>
        φ.app _ ((nerve (RectFam.{1} 0)).σ 0 (nerveEquiv.symm onePoint),
          SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})))) hm).trans
      (σ_naturality_apply (moduleInclusion (nerve (RectFam.{1} 0)) ≫ Φ) 0 _))
  obtain ⟨e, he⟩ := key h₀ h₁ hm
  obtain ⟨e', he'⟩ := key h₀' h₁' hm'
  refine congrArg (fun τ => τ.app c) (ha.hom_ext (hΦ.isSegal_colours onePoint)
    (hΨ.isSegal_colours onePoint) (t := θ h₀ h₁) (t' := θ h₀' h₁')
    (congrArg total.map (he.trans he'.symm)) ?_)
  have : IsIso (total.map (eqToHom e)) := inferInstance
  exact ((isIso_iff_bijective _).1 ((congrArg (fun φ => IsIso (total.map φ)) he).mpr this)).2

end FurtherTheory.SetCentres

end
