/-
The boundary is met everywhere in the moduli of four-pointed spheres and of one-pointed tori.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.SphereFamily
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.TorusFamily
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation

/-!
# The boundary of `M̄_{0,4}` and `M̄_{1,1}`

In both spaces the smooth curves form a connected set and some curve has a node.  So, where the
smooth curves are dense, every nonempty clopen set contains a curve with a node.

## Main results

* `exists_nodes_zero_four`, `exists_nodes_one_one`.
* `exists_nodes_of_isClopen_zero_four`, `exists_nodes_of_isClopen_one_one`.
-/

open Function Set Topology RiemannSurface Canon.Models.RiemannSphereOnePoint
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

/-- The sphere has one component, of genus zero. -/
theorem genus_components_sphere :
    (∑ᶠ K : ConnectedComponents (OnePoint ℂ),
        Surface.genus {x // ConnectedComponents.mk x = K}) = 0 ∧
      Nat.card (ConnectedComponents (OnePoint ℂ)) = 1 ∧
        ∀ x : OnePoint ℂ, connectedComponent x = univ ∧
          Surface.genus (connectedComponent x) = 0 := by
  have hg : Surface.genus (OnePoint ℂ) = 0 := genus_eq_zero_of_homeomorph (Homeomorph.refl _)
  obtain ⟨hsum, hcard⟩ := sum_genus_of_connected (X := OnePoint ℂ)
  refine ⟨hsum.trans hg, hcard, fun x => ?_⟩
  have hu : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  exact ⟨hu, by rw [hu, genus_eq_of_homeomorph (Homeomorph.Set.univ (OnePoint ℂ)), hg]⟩

/-- **Some one-pointed curve of genus one has a node.** -/
theorem exists_nodes_one_one : ∃ C : StableNodalCurve 1 1, C.nodes ≠ 0 := by
  obtain ⟨hsum, hcard, hx⟩ := genus_components_sphere
  set z₀ : OnePoint ℂ := ((0 : ℂ) : OnePoint ℂ) with hz₀
  obtain ⟨C, e, hP, -⟩ := exists_stableNodalCurve (X := OnePoint ℂ) 1
    ({s(z₀, OnePoint.infty)} : Set (Sym2 (OnePoint ℂ))) (finite_singleton _) (by simp [z₀])
    (by simp) (fun _ : Fin 1 => ((1 : ℂ) : OnePoint ℂ)) (injective_of_subsingleton _)
    (by simp [z₀]) (fun F hF _ x y => PreconnectedSpace.constant inferInstance hF)
    (by rw [hsum, hcard, ncard_singleton]) fun x => by
      obtain ⟨hu, hg⟩ := hx x
      rw [hg, hu, inter_univ]
      have : (range (fun _ : Fin 1 => ((1 : ℂ) : OnePoint ℂ)) ∪
          {y | ∃ z ∈ ({s(z₀, OnePoint.infty)} : Set (Sym2 (OnePoint ℂ))), y ∈ z}) =
          ({((1 : ℂ) : OnePoint ℂ), z₀, OnePoint.infty} : Set (OnePoint ℂ)) := by
        ext y
        simp
      rw [this, ncard_insert_of_notMem (by simp [z₀]), ncard_pair (by simp [z₀])]
  refine ⟨C, ?_⟩
  rw [← ncard_nodePairs, ← hP, image_singleton, ncard_singleton]
  exact one_ne_zero

/-- **Some four-pointed curve of genus zero has a node.** -/
theorem exists_nodes_zero_four : ∃ C : StableNodalCurve 0 4, C.nodes ≠ 0 := by
  obtain ⟨hsum, hcard, hx⟩ := genus_components_sphere
  let X := Σ _ : Bool, OnePoint ℂ
  let i : ∀ _ : Bool, OnePoint ℂ → X := fun v x => ⟨v, x⟩
  have he : ∀ v, IsOpenEmbedding (i v) := fun v =>
    IsOpenEmbedding.sigmaMk (σ := fun _ : Bool => OnePoint ℂ) (i := v)
  have hb : Bijective fun p : Σ _ : Bool, OnePoint ℂ => i p.1 p.2 := bijective_id
  have : Finite (ConnectedComponents (OnePoint ℂ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact one_ne_zero)
  obtain ⟨hsum', hcard'⟩ := sum_genus_and_card_of_partition he hb
  set P : Set (Sym2 X) := {s(i false OnePoint.infty, i true OnePoint.infty)}
  let m : Fin 4 → X :=
    ![i false ((0 : ℂ) : OnePoint ℂ), i false ((1 : ℂ) : OnePoint ℂ),
      i true ((0 : ℂ) : OnePoint ℂ), i true ((1 : ℂ) : OnePoint ℂ)]
  have hm : Injective m := fun j k h => by
    fin_cases j <;> fin_cases k <;> simp [m, i, X, Sigma.ext_iff] at h ⊢
  obtain ⟨C, e, hP, -⟩ := exists_stableNodalCurve (X := X) 0 P (finite_singleton _)
    (by simp [P, i, X, Sigma.ext_iff]) (by simp [P]) m hm
    (fun j z hz h => by
      simp only [P, mem_singleton_iff] at hz
      subst hz
      fin_cases j <;> simp [m, i, X, Sigma.ext_iff] at h)
    (fun F hF h => by
      have hconst : ∀ v x, F (i v x) = F (i v OnePoint.infty) := fun v x =>
        PreconnectedSpace.constant (f := fun x => F (i v x)) inferInstance
          (hF.comp (he v).continuous)
      have hj := h _ (mem_singleton _) _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _)
      rintro ⟨v, x⟩ ⟨w, y⟩
      show F (i v x) = F (i w y)
      rw [hconst v x, hconst w y]
      cases v <;> cases w
      exacts [rfl, hj, hj.symm, rfl])
    (by rw [hsum', hcard', Fintype.sum_bool, Fintype.sum_bool, hsum, hcard, ncard_singleton]; rfl)
    fun ⟨v, x⟩ => by
      rw [genus_connectedComponent_apply he hb v x, (hx x).2,
        show connectedComponent (⟨v, x⟩ : X) = range (i v) by
          rw [← image_univ, ← (hx x).1]; exact connectedComponent_apply he hb v x]
      have : (range m ∪ {y | ∃ z ∈ P, y ∈ z}) ∩ range (i v) =
          i v '' {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} := by
        ext ⟨w, y⟩
        cases v <;> cases w <;>
          simp [P, i, m, X, Sigma.ext_iff, @eq_comm _ _ y] <;> tauto
      rw [this, ncard_image_of_injective _ (he v).injective, ncard_insert_of_notMem (by simp),
        ncard_pair (by simp)]
  refine ⟨C, ?_⟩
  rw [← ncard_nodePairs, ← hP, image_singleton, ncard_singleton]
  exact one_ne_zero

variable {g n : ℕ}

/-- **The boundary is met everywhere** if the smooth curves are connected and dense and some curve
has a node. -/
theorem exists_nodes_of_isClopen_of_isConnected
    (hs : IsConnected {x : StableNodalCurve.Moduli g n |
      ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x})
    (hd : Dense {x : StableNodalCurve.Moduli g n |
      ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x})
    (hn : ∃ C : StableNodalCurve g n, C.nodes ≠ 0)
    {V : Set (StableNodalCurve.Moduli g n)} (hV : IsClopen V) (hne : V.Nonempty) :
    ∃ C, StableNodalCurve.Moduli.mk C ∈ V ∧ C.nodes ≠ 0 := by
  obtain ⟨x, hx, hxs⟩ := hd.inter_open_nonempty V hV.isOpen hne
  have huniv : V = univ := eq_univ_of_univ_subset <| hd.closure_eq ▸
    closure_minimal (hs.isPreconnected.subset_isClopen hV ⟨x, hxs, hx⟩) hV.isClosed
  obtain ⟨C, hC⟩ := hn
  exact ⟨C, huniv ▸ mem_univ _, hC⟩

/-- **Every component of `M̄_{0,4}` meets the boundary**, as the smooth curves are dense. -/
theorem exists_nodes_of_isClopen_zero_four
    (hd : Dense {x : StableNodalCurve.Moduli 0 4 |
      ∃ C : StableNodalCurve 0 4, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x})
    {V : Set (StableNodalCurve.Moduli 0 4)} (hV : IsClopen V) (hne : V.Nonempty) :
    ∃ C, StableNodalCurve.Moduli.mk C ∈ V ∧ C.nodes ≠ 0 :=
  exists_nodes_of_isClopen_of_isConnected isPathConnected_smooth_zero_four.isConnected hd
    exists_nodes_zero_four hV hne

/-- **Every component of `M̄_{1,1}` meets the boundary**, as the smooth curves are dense. -/
theorem exists_nodes_of_isClopen_one_one
    (hd : Dense {x : StableNodalCurve.Moduli 1 1 |
      ∃ C : StableNodalCurve 1 1, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x})
    {V : Set (StableNodalCurve.Moduli 1 1)} (hV : IsClopen V) (hne : V.Nonempty) :
    ∃ C, StableNodalCurve.Moduli.mk C ∈ V ∧ C.nodes ≠ 0 :=
  exists_nodes_of_isClopen_of_isConnected isPathConnected_smooth_one_one.isConnected hd
    exists_nodes_one_one hV hne

end StableMappingClass.Moduli
