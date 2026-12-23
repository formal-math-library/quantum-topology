/-
The core of a filling of a manifold with torus ends is the core of a Dehn filling.
-/
import Canon.Lemmas.Links3.Covering.CyclicCoverHomology
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Filling
import Canon.Published3.Manifold3.FillingCore

/-!
# The core of a filled torus end

Let `M` be `E` with one end filled by an open solid torus `S¹ × ℂ`.  Without the solid torus
`S¹ × {|u| < 1}` the manifold `M` is a space inside `E`, bounded by the torus `S¹ × {|u| = 1}`,
and `M` is the Dehn filling of this space along that torus.  The core of the filled end is the
class modulo torsion of the core of the Dehn filling.

## Main results

* `Published3.Links.FillingCore.homeomorph`: the manifold is a Dehn filling.
* `Published3.Links.FillingCore.core_eq`: the two cores have the same class.
-/

open AlgebraicTopology FundamentalGroup Set SeibergWitten.TorsionSide SingularHomology

noncomputable section

namespace Published3.Links.FillingCore

/-- The class of the core of a solid torus of a Dehn filling is the image of the class of the
identity loop of the circle. -/
theorem fillingCoreClass_eq {S ι : Type} [TopologicalSpace S] (b : ι → C(Circle × Circle, S))
    (i : ι) :
    fillingCoreClass b i = integralH1.map (fillingCore b i) integralH1.circleGenerator := by
  rw [integralH1.map_circleGenerator]
  exact cycleClass_comp_eq_loopClass (circleLoop (fillingCore b i))

variable {E M : TorusManifold} (f : TorusFilling E M)

/-- The filled manifold without the open solid torus of radius one. -/
def rest : Set M.carrier :=
  (f.solidTorus '' {p | ‖p.2‖ < 1})ᶜ

/-- What is left lies in the manifold that was filled. -/
theorem rest_subset : rest f ⊆ range f.incl := fun x hx => by
  rcases (f.range_union.ge (mem_univ x) : x ∈ range f.incl ∪ range f.solidTorus) with h | ⟨p, rfl⟩
  · exact h
  · refine (f.image_compl_core.le ⟨p, fun h0 => hx ⟨p, ?_, rfl⟩, rfl⟩).1
    simp [h0]

theorem solidTorus_mem_rest {p : Circle × ℂ} : f.solidTorus p ∈ rest f ↔ 1 ≤ ‖p.2‖ := by
  simp [rest, f.isOpenEmbedding_solidTorus.injective.mem_set_image]

/-- The torus that bounds the rest. -/
def boundaryTorus : C(Circle × Circle, rest f) where
  toFun p := ⟨f.solidTorus (p.1, p.2), (solidTorus_mem_rest f).2 p.2.norm_coe.ge⟩
  continuous_toFun := (f.solidTorus.continuous.comp (by fun_prop)).subtype_mk _

/-- The closed solid torus of radius one in the filled manifold. -/
def closedTorus : C(Circle × Metric.closedBall (0 : ℂ) 1, M.carrier) :=
  f.solidTorus.comp ⟨fun p => (p.1, p.2), by fun_prop⟩

theorem injective_closedTorus : Function.Injective (closedTorus f) :=
  f.isOpenEmbedding_solidTorus.injective.comp fun _ _ h =>
    Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)

/-- The map of the rest and of the solid torus to the filled manifold. -/
def gluingMap : C(rest f ⊕ (_ : Unit) × (Circle × Metric.closedBall (0 : ℂ) 1), M.carrier) where
  toFun := Sum.elim Subtype.val fun x => closedTorus f x.2
  continuous_toFun := continuous_sumElim.2
    ⟨continuous_subtype_val, continuous_sigma fun _ => (closedTorus f).continuous⟩

theorem isClosedMap_gluingMap : IsClosedMap (gluingMap f) :=
  .sumElim (f.isOpenEmbedding_solidTorus.isOpenMap _ (isOpen_lt (by fun_prop)
    continuous_const)).isClosed_compl.isClosedMap_subtype_val
    (continuous_sigma fun _ => (closedTorus f).continuous).isClosedMap

/-- The map of the Dehn filling of the rest to the filled manifold. -/
def fillingMap : DehnFilling (fun _ : Unit => boundaryTorus f) → M.carrier :=
  Quot.lift (gluingMap f) <| by
    rintro _ _ ⟨-, z, u, rfl, rfl⟩
    rfl

/-- A point of the rest and a point of the solid torus with the same image are glued. -/
theorem ofSpace_eq_ofSolidTorus {x : rest f} {p : Circle × Metric.closedBall (0 : ℂ) 1}
    (h : (x : M.carrier) = closedTorus f p) :
    DehnFilling.ofSpace (fun _ : Unit => boundaryTorus f) x = DehnFilling.ofSolidTorus _ () p := by
  have hp : ‖(p.2 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 p.2.2)
    ((solidTorus_mem_rest f).1 (h ▸ x.2))
  have h' : DehnFilling.ofSolidTorus (fun _ : Unit => boundaryTorus f) () p =
      DehnFilling.ofSpace _ (boundaryTorus f (p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp⟩)) :=
    Quot.sound ⟨(), p.1, _, rfl, rfl⟩
  exact (congrArg (DehnFilling.ofSpace _) (Subtype.ext h)).trans h'.symm

theorem bijective_fillingMap : Function.Bijective (fillingMap f) := by
  refine ⟨?_, fun x => ?_⟩
  · rintro ⟨x | ⟨⟨⟩, p⟩⟩ ⟨y | ⟨⟨⟩, q⟩⟩ h
    · exact congrArg (DehnFilling.ofSpace _) (Subtype.ext h)
    · exact ofSpace_eq_ofSolidTorus f h
    · exact (ofSpace_eq_ofSolidTorus f h.symm).symm
    · exact congrArg (DehnFilling.ofSolidTorus _ ()) (injective_closedTorus f h)
  · by_cases hx : x ∈ rest f
    · exact ⟨DehnFilling.ofSpace _ ⟨x, hx⟩, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := not_not.1 hx
      exact ⟨DehnFilling.ofSolidTorus _ () (p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp.le⟩), rfl⟩

/-- The filled manifold is the Dehn filling of the rest along the torus that bounds it. -/
def homeomorph : DehnFilling (fun _ : Unit => boundaryTorus f) ≃ₜ M.carrier :=
  (Equiv.ofBijective _ (bijective_fillingMap f)).toHomeomorphOfContinuousClosed
    (continuous_quot_lift _ (gluingMap f).continuous)
    (.of_comp_surjective Quot.mk_surjective continuous_quot_mk (isClosedMap_gluingMap f))

/-- The homeomorphism is the identity on the rest. -/
theorem homeomorph_ofSpace (x : rest f) : homeomorph f (DehnFilling.ofSpace _ x) = x :=
  rfl

/-- On the solid torus the homeomorphism is the solid torus of the filling. -/
theorem homeomorph_ofSolidTorus (p : Circle × Metric.closedBall (0 : ℂ) 1) :
    homeomorph f (DehnFilling.ofSolidTorus _ () p) = f.solidTorus (p.1, p.2) :=
  rfl

/-- **The core of a filled torus end** is the class modulo torsion of the core of the Dehn
filling. -/
theorem core_eq :
    f.core = M.classMap (integralH1.map (homeomorph f)
      (fillingCoreClass (fun _ : Unit => boundaryTorus f) ())) := by
  rw [fillingCoreClass_eq, ← integralH1.map_comp_apply]
  rfl

end Published3.Links.FillingCore
