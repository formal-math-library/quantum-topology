import Canon.Lemmas.SatakeTheory.Existence.FinalSources
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries
import Canon.Lemmas.SatakeTheory.Tori.Mates.CounitWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.TransportFactor
import Canon.Lemmas.SatakeTheory.Tori.Mates.WordFamilies

/-!
# Adjoints over the base compared with transports

A map of coCartesian fibrations over the base that need not keep coCartesian edges is compared with
the transports by a transformation between maps of the fibres.  It is invertible at the objects
whose coCartesian edges are kept.  For a right adjoint over the base of a map that commutes with the
action of words, it is colocal where the action of words keeps the counit couniversal.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main definitions and results

* `SatakeTheory.hoFibre`: the homotopy category of a fibre of a map over the base.
* `SatakeTheory.exists_mate`: the comparison.
* `SatakeTheory.exists_mate_of_adjunction`: the comparison for a right adjoint.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  SegalAction
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.SegalFibration (mapHo mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory

variable {D : Type w} [Category.{0} D] {K M N : SSet.{w}} {pM : M ⟶ nerve D} {pN : N ⟶ nerve D}
  {d o : D}

section

variable [Quasicategory M] [Quasicategory N] {ρ : N ⟶ M} (hρ : ρ ≫ pM = pN)

/-- **A map of families compared with transports.** -/
theorem exists_mate (hM : IsCoCartesianFibration pM) {s : d ⟶ o}
    {a : K ⟶ (fibre pN (nerveEquiv.symm d) : SSet.{w})}
    {b : K ⟶ (fibre pN (nerveEquiv.symm o) : SSet.{w})} (hb : Carries pN s a b)
    {c : K ⟶ (fibre pM (nerveEquiv.symm o) : SSet.{w})}
    (hc : Carries pM s (a ≫ fibreMap ρ hρ _) c) :
    ∃ (θ : K ⊗ Δ[1] ⟶ (fibre pM (nerveEquiv.symm o) : SSet.{w})) (θ₀ : ι₀ ≫ θ = c)
      (θ₁ : ι₁ ≫ θ = b ≫ fibreMap ρ hρ _), ∀ k : K _⦋0⦌,
        ∃ (β : HomotopyCategory.mk (V := (truncation 2).obj N) (a.app _ k).1 ⟶
            HomotopyCategory.mk (b.app _ k).1)
          (κ : (mapHo ρ).obj (HomotopyCategory.mk (a.app _ k).1) ⟶
            HomotopyCategory.mk (V := (truncation 2).obj M) (c.app _ k).1),
          (indexFunctor pN).IsStronglyCocartesian s β ∧
            (indexFunctor pM).IsStronglyCocartesian s κ ∧
              κ ≫ (mapHo (fibre pM _).ι).map
                (HomotopyCategory.homMk (component θ θ₀ θ₁ k).toTruncated) = (mapHo ρ).map β := by
  obtain ⟨h, ⟨hp, hcc⟩, h₀, h₁⟩ := hb
  obtain ⟨j, hj, j₀, j₁⟩ := hc
  have hι (x) : (fibre pN x).ι ≫ ρ = fibreMap ρ hρ x ≫ (fibre pM x).ι :=
    (Subcomplex.lift_ι _ _).symm
  have hhρ {x : D} {i : K ⟶ K ⊗ Δ[1]} {a : K ⟶ (fibre pN (nerveEquiv.symm x) : SSet.{w})}
      (h₀ : i ≫ h = a ≫ (fibre pN (nerveEquiv.symm x)).ι) :
      i ≫ h ≫ ρ = (a ≫ fibreMap ρ hρ _) ≫ (fibre pM (nerveEquiv.symm x)).ι :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ) h₀).trans ((Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) (hι _)).trans (Category.assoc _ _ _).symm)))
  have hhp : (h ≫ ρ) ≫ pM = snd K Δ[1] ≫ SSet.yonedaEquiv.symm (nerve.edgeMk s).edge := by
    rw [Category.assoc, hρ, hp]
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := exists_transport_factor hM (nerve.edgeMk s) hj hhp
    (j₀.trans (hhρ h₀).symm) j₁ (hhρ h₁)
  have hc {X : SSet.{w}} {p : X ⟶ nerve D} {h : K ⊗ Δ[1] ⟶ X}
      (hp : h ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm (nerve.edgeMk s).edge) (k : K _⦋0⦌) :
      p.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) = ComposableArrows.mk₁ s :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (by
      rw [Category.assoc, hp]
      exact component_snd_yonedaEquiv_symm _ k)
  refine ⟨θ, θ₀, θ₁, fun k => ?_⟩
  let β := component h h₀ h₁ k
  let κ := component j j₀ j₁ k
  obtain ⟨σ⟩ := hθ k κ (β.map ρ) ((component θ θ₀ θ₁ k).map (fibre pM _).ι) rfl
    (SSet.yonedaEquiv_comp _ _).symm rfl
  exact ⟨HomotopyCategory.homMk β.toTruncated, HomotopyCategory.homMk κ.toTruncated,
    IsCoCartesianEdge.isStronglyCocartesian_homMk (e := β) (hcc k) s (hc hp k),
    IsCoCartesianEdge.isStronglyCocartesian_homMk (e := κ) (hj.2 k) s (hc hj.1 k),
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨σ⟩⟩

end

variable {C : SSet.{w}} {p : C ⟶ nerve D} {κ : M ⟶ C} {γ : N ⟶ C}

/-- The homotopy category of a fibre of a map over the base. -/
def hoFibre (hκ : κ ≫ p = pM) (o : D) :
    ((truncation 2).obj (fibre pM (nerveEquiv.symm o) : SSet.{w})).HomotopyCategory ⥤
      (mapHo κ ⋙ indexFunctor p).Fiber o :=
  Functor.Fiber.inducedFunctor (F := mapHo (fibre pM (nerveEquiv.symm o)).ι) (by
    rw [mapHo_comp_indexFunctor, hκ]
    exact indexFunctor_fibre pM _)

/-- It is the fibre of the homotopy category. -/
instance isEquivalence_hoFibre [Quasicategory M] [InnerFibration pM] (hκ : κ ≫ p = pM) (o : D) :
    (hoFibre hκ o).IsEquivalence := by
  subst hκ
  exact SegalFibration.isEquivalence_fibreHoAt p κ ‹_› (nerveEquiv.symm o)

variable [Quasicategory M] [Quasicategory N] (hκ : κ ≫ p = pM) (hγ : γ ≫ p = pN) {ρ : N ⟶ M}
  (hρ : ρ ≫ pM = pN) {F : LinearHom (indexFunctor p) (mapHo κ) (mapHo γ)}
  (adj : F.toFunctor ⊣ mapHo ρ)
  (hε : ∀ n, (mapHo γ ⋙ indexFunctor p).IsHomLift (𝟙 ((mapHo γ ⋙ indexFunctor p).obj n))
    (adj.counit.app n))

omit [Quasicategory M] [Quasicategory N] in
include hκ hγ hρ in
/-- A map over the base, on homotopy categories. -/
theorem isHomLift_mapHo {R S : D} (f : R ⟶ S) {n n' : ((truncation 2).obj N).HomotopyCategory}
    (φ : n ⟶ n') (h : (mapHo γ ⋙ indexFunctor p).IsHomLift f φ) :
    (mapHo κ ⋙ indexFunctor p).IsHomLift f ((mapHo ρ).map φ) := by
  rw [mapHo_comp_indexFunctor, hκ]
  rw [mapHo_comp_indexFunctor, hγ, ← hρ, ← mapHo_comp_indexFunctor] at h
  exact isHomLift_map_of_comp _ _ f φ

variable {T : ∀ ⦃d : D⦄, (d ⟶ o) → Prop} (hr : IsTensored (indexFunctor p) (mapHo κ) o T)
  (hr' : IsTensored (indexFunctor p) (mapHo γ) o T)

include hr in
/-- **A right adjoint over the base compared with transports**: coCartesian edges are kept where the
comparison is invertible, and arrows into it are given by the action of words on the counit. -/
theorem exists_mate_of_adjunction (hM : IsCoCartesianFibration pM) {s t : d ⟶ o} (ht : T t)
    {a : K ⟶ (fibre pN (nerveEquiv.symm d) : SSet.{w})}
    {b : K ⟶ (fibre pN (nerveEquiv.symm o) : SSet.{w})} (hb : Carries pN s a b)
    {c : K ⟶ (fibre pM (nerveEquiv.symm o) : SSet.{w})}
    (hc : Carries pM s (a ≫ fibreMap ρ hρ _) c) :
    ∃ (θ : K ⊗ Δ[1] ⟶ (fibre pM (nerveEquiv.symm o) : SSet.{w})) (θ₀ : ι₀ ≫ θ = c)
      (θ₁ : ι₁ ≫ θ = b ≫ fibreMap ρ hρ _), ∀ k : K _⦋0⦌,
        (IsIso (HomotopyCategory.homMk (component θ θ₀ θ₁ k).toTruncated) →
          KeepsAt (indexFunctor pN) (indexFunctor pM) (mapHo ρ) s
            (HomotopyCategory.mk (a.app _ k).1)) ∧
        ∀ {v : (indexFunctor p).Fiber d} (i : (mapHo γ).obj (HomotopyCategory.mk (a.app _ k).1) ≅
            Functor.Fiber.fiberInclusion.obj v), (indexFunctor p).IsHomLift (𝟙 d) i.hom →
          ∀ {n : (mapHo γ ⋙ indexFunctor p).Fiber o}
            (π : HomotopyCategory.mk (a.app _ k).1 ⟶ Functor.Fiber.fiberInclusion.obj n),
            (mapHo γ ⋙ indexFunctor p).IsStronglyCocartesian t π →
              ∀ V : (mapHo κ ⋙ indexFunctor p).Fiber o,
                (Function.Bijective fun e : V ⟶
                    (hoFibre hκ o).obj (HomotopyCategory.mk (c.app _ k)) =>
                  e ≫ (hoFibre hκ o).map
                    (HomotopyCategory.homMk (component θ θ₀ θ₁ k).toTruncated)) ↔
                Function.Bijective fun e : V ⟶ hr.valueFiber ((fibreWord s ht).obj v)
                    (adjointValue (isHomLift_mapHo hκ hγ hρ) n) =>
                  F.fibreFunctor.map e ≫ actHom F hr hr' ((fibreWord s ht).obj v)
                    (counitHom adj (isHomLift_mapHo hκ hγ hρ) hε n) := by
  obtain ⟨θ, θ₀, θ₁, h⟩ := exists_mate hρ hM hb hc
  refine ⟨θ, θ₀, θ₁, fun k => ?_⟩
  obtain ⟨β, χ, hβ, hχ, hθ⟩ := h k
  refine ⟨fun hi => ?_, fun {v} i hi {n} π hπ V => ?_⟩
  · let φ := HomotopyCategory.homMk (component θ θ₀ θ₁ k).toTruncated
    let f : HomotopyCategory.mk (c.app _ k).1 ⟶ (mapHo ρ).obj (HomotopyCategory.mk (b.app _ k).1) :=
      (mapHo (fibre pM (nerveEquiv.symm o)).ι).map φ
    have hf : (indexFunctor pM).IsHomLift (𝟙 o) f :=
      ((fibreToFiber pM (nerveEquiv.symm o)).map φ).2
    have : IsIso f := ((mapHo (fibre pM (nerveEquiv.symm o)).ι).mapIso (asIso φ)).isIso_hom
    have := Functor.IsStronglyCocartesian.of_isIso (indexFunctor pM) (𝟙 o) f
    have h : (indexFunctor pM).IsStronglyCocartesian (s ≫ 𝟙 o) (χ ≫ f) := inferInstance
    rw [Category.comp_id] at h
    have : (indexFunctor pM).IsStronglyCocartesian s ((mapHo ρ).map β) := hθ ▸ h
    exact .of_map ((mapHo_comp_indexFunctor pM ρ).trans (congrArg indexFunctor hρ)) β
  · let W := (fibreWord s ht).obj v
    let i' : (mapHo γ).obj (HomotopyCategory.mk (a.app _ k).1) ≅ W.obj := i
    have : (indexFunctor p).IsHomLift (𝟙 ((indexFunctor p).obj W.obj)) i'.hom := by
      have e : (indexFunctor p).obj W.obj = d := v.2
      rwa [e]
    let z := (hoFibre hγ o).obj (HomotopyCategory.mk (b.app _ k))
    let y := (hoFibre hκ o).obj (HomotopyCategory.mk (c.app _ k))
    let β' : HomotopyCategory.mk (a.app _ k).1 ⟶ Functor.Fiber.fiberInclusion.obj z := β
    let χ' : (mapHo ρ).obj (HomotopyCategory.mk (a.app _ k).1) ⟶
      Functor.Fiber.fiberInclusion.obj y := χ
    rw [← (mapHo_comp_indexFunctor p γ).trans (congrArg indexFunctor hγ)] at hβ
    rw [← (mapHo_comp_indexFunctor p κ).trans (congrArg indexFunctor hκ)] at hχ
    have : (mapHo γ ⋙ indexFunctor p).IsStronglyCocartesian W.t π :=
      isStronglyCocartesian_eqToHom_comp hπ v.2
    have : (mapHo γ ⋙ indexFunctor p).IsStronglyCocartesian W.s β' :=
      isStronglyCocartesian_eqToHom_comp hβ v.2
    have : (mapHo κ ⋙ indexFunctor p).IsStronglyCocartesian W.s χ' :=
      isStronglyCocartesian_eqToHom_comp hχ v.2
    exact bijective_comp_iff_actHom adj (isHomLift_mapHo hκ hγ hρ) hε hr hr' W i' π β' χ'
      ((hoFibre hκ o).map (HomotopyCategory.homMk (component θ θ₀ θ₁ k).toTruncated)) hθ V

end SatakeTheory
