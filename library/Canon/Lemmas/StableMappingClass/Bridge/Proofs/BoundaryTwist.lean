/-
The twist about the boundary circle of a capped surface.
-/
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BasedCapping
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.SwirlAction
import Canon.Lemmas.StableMappingClass.Gluing.Extend

/-!
# The twist about the boundary

A surface with one boundary circle, capped by a disc, carries the restrictions of the integral
swirls of the disc.  They are the identity near the boundary and conjugate the fundamental group
by the powers of the boundary class.

## Main results

* `StableMappingClass.map_toPunctured_mapOfEq`: actions read in the punctured capped surface.
* `StableMappingClass.exists_boundaryTwist`: the twists and their action.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace StableMappingClass

/-- Maps intertwined by a map intertwine the induced endomorphisms. -/
theorem map_mapOfEq_of_semiconj {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (i : C(A, B)) (f : C(A, A)) (T : C(B, B)) (h : ∀ x, i (f x) = T (i x)) {x : A} (hx : f x = x)
    (hT : T (i x) = i x) (a : FundamentalGroup A x) :
    FundamentalGroup.map i x (mapOfEq f hx a) = mapOfEq T hT (FundamentalGroup.map i x a) := by
  induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [mapOfEq_apply, FundamentalGroup.map_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg _ (Path.ext (funext fun t => h (p t)))

/-- A homeomorphism fixing a point, on the complement of the point. -/
def puncturedHomeo {X : Type*} [TopologicalSpace X] {p : X} (F : X ≃ₜ X) (hF : F p = p) :
    ({p}ᶜ : Set X) ≃ₜ ({p}ᶜ : Set X) :=
  F.subtype fun y => by
    simp only [mem_compl_iff, mem_singleton_iff]
    exact not_congr ⟨fun h => h ▸ hF, fun h => F.injective (h.trans hF.symm)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  (κ : QuantumRep.Capping S X 1)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The action of a map of the surface is that of any map of the punctured capped surface which
restricts to it. -/
theorem map_toPunctured_mapOfEq (f : S ≃ₜ S) (F : X ≃ₜ X)
    (hFf : ∀ x, κ.map (f x) = F (κ.map x)) (hF0 : F (κ.disc 0 0) = κ.disc 0 0) {x : S}
    (hx : f x = x) (a : FundamentalGroup S x) :
    FundamentalGroup.map (toPunctured κ) x (mapOfEq (f : C(S, S)) hx a) =
      mapOfEq (puncturedHomeo F hF0 : C(({κ.disc 0 0}ᶜ : Set X), ({κ.disc 0 0}ᶜ : Set X)))
        (show puncturedHomeo F hF0 (toPunctured κ x) = toPunctured κ x from
          Subtype.ext ((hFf x).symm.trans (congrArg κ.map hx)))
        (FundamentalGroup.map (toPunctured κ) x a) :=
  map_mapOfEq_of_semiconj (toPunctured κ) (f : C(S, S))
    (puncturedHomeo F hF0 : C(({κ.disc 0 0}ᶜ : Set X), ({κ.disc 0 0}ᶜ : Set X)))
    (fun y => Subtype.ext (hFf y)) hx _ a

variable [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) X}

/-- **The twists about the boundary.**  They are restrictions of swirls, are the identity near
the boundary and conjugate the fundamental group by the powers of the boundary class. -/
theorem exists_boundaryTwist (hκ : o.Preserves o' κ.map) (c : C(Circle, S))
    (hc : ∀ z, κ.map (c z) = κ.disc 0 (Surface.circlePlane z))
    (hcb : c 1 ∈ (𝓡∂ 2).boundary S) (k : ℤ) :
    ∃ f : nearFixing o,
      (∀ x, κ.map ((f : S ≃ₜ S) x) = swirl (κ.disc 0) k (κ.map x)) ∧
      ∀ a, boundaryAction (o := o) hcb (QuotientGroup.mk ⟨f, nearFixing_le f.2⟩) a =
        circleClass c ^ k * a * (circleClass c ^ k)⁻¹ := by
  set D := κ.disc 0 with hD
  have hDs := κ.contMDiff_disc 0
  have hDi := κ.injective_disc 0
  have hemb : IsOpenEmbedding D :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hDs.continuous hDi
      (Manifold.isOpenMap_of_bijective_mfderiv (hDs.of_le (by simp)) (κ.bijective_mfderiv_disc 0))
  set F := swirlHomeo hDs hDi (κ.bijective_mfderiv_disc 0) k with hF
  have hFm := swirlHomeo_mem_diffeoGroup o' hDs hDi (κ.bijective_mfderiv_disc 0) k
  have hFm' : F ∈ Surface.diffeoGroup o' (∅ : Set X) := ⟨hFm.1, image_empty _⟩
  have hFV : ∀ y ∈ D '' ball 0 2, F y = y := by
    rintro _ ⟨z, hz, rfl⟩
    exact (swirl_apply hDi _ z).trans
      (congrArg D (planeSwirl_intCast_of_le_two k (le_of_lt (by simpa using hz))))
  have hV : IsOpen (D '' ball 0 2) := hemb.isOpenMap _ isOpen_ball
  obtain ⟨f, hf⟩ := κ.exists_diffeoGroup_map_eq hκ ⟨F, hFm'⟩ hV (fun i z hz =>
    ⟨z, by simp; linarith, by rw [Subsingleton.elim i 0]⟩) hFV
  have hnear : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ x in 𝓝 b, (f : S ≃ₜ S) x = x := by
    intro b hb
    have hbV : κ.map b ∈ D '' ball 0 2 := by
      have h : κ.map b ∈ D '' sphere 0 1 := image_boundary_eq κ ▸ mem_image_of_mem _ hb
      exact image_mono (fun z hz => by simp_all) h
    filter_upwards [(hV.preimage κ.contMDiff_map.continuous).mem_nhds hbV] with x hx
    exact κ.injective_map ((hf x).trans (hFV _ hx))
  refine ⟨⟨f, f.2, hnear⟩, hf, fun a => ?_⟩
  rw [boundaryAction_mk_apply]
  refine (bijective_map_toPunctured κ (c 1)).1 ?_
  have hF0 : F (D 0) = D 0 := hFV _ ⟨0, by simp, rfl⟩
  have hfix : (f : S ≃ₜ S) (c 1) = c 1 := f.2.1.2 _ hcb
  rw [map_toPunctured_mapOfEq κ (f : S ≃ₜ S) F hf hF0 hfix a]
  have hγ := mapOfEq_swirl hemb k
    (puncturedHomeo F hF0 : C(({D 0}ᶜ : Set X), ({D 0}ᶜ : Set X))) (fun y => rfl)
    ((toPunctured κ).comp c) (fun z => hc z)
    (show puncturedHomeo F hF0 (toPunctured κ (c 1)) = toPunctured κ (c 1) from
      Subtype.ext ((hf _).symm.trans (congrArg κ.map hfix)))
    (FundamentalGroup.map (toPunctured κ) (c 1) a)
  refine hγ.trans ?_
  rw [map_mul, map_mul, map_inv, map_zpow]
  rfl

end StableMappingClass
