/-
A solid torus that is tame from outside but is not a neighbourhood of its core.
-/
import Canon.Lemmas.Manifold3.SolidTorusSurgeryHomeomorph
import Canon.Lemmas.Manifold3.DehnFillingExists

/-!
# The sticky solid torus

The *sticky solid torus* is the solid torus `S¹ × D²` with fewer open sets: a set is open if it
is open in the solid torus and contains the boundary point `(1, 1)` whenever it contains the core
point `(1, 0)`.  So the neighbourhoods of the core point are its usual neighbourhoods that also
contain the boundary point, and nothing else changes.

The solid torus of half the thickness, `Manifold3.StickySolidTorus.tube`, is embedded in this
space, and the complement of the image of the open solid torus is the shell `1/2 ≤ |w| ≤ 1` with
its usual topology: a 3-manifold whose boundary contains the torus `|w| = 1/2`, and which has
Dehn fillings along this torus.  But the image of the open solid torus is not open, since it
contains the core point and not the boundary point.  This separates the condition that a tube
be a neighbourhood of its core from the conditions on the complement of the tube.

* `Manifold3.StickySolidTorus.isClosedEmbedding_tube`: the thinner solid torus is embedded.
* `Manifold3.StickySolidTorus.not_isOpen_image_tube`: the image of its interior is not open.
* `Manifold3.StickySolidTorus.isTopologicalManifold_compl_image_tube`,
  `Manifold3.StickySolidTorus.preimage_image_tube_subset_boundary`: the complement of that image
  is a 3-manifold whose boundary contains the image of the boundary torus.
* `Manifold3.StickySolidTorus.exists_isDehnFilling_compl_image_tube`: this complement has a Dehn
  filling along the image of the boundary torus and the image of the meridian.
-/

open Set Metric Topology

namespace Manifold3

/-- The sticky solid torus: the points of the solid torus `S¹ × D²`, with the topology in which
a set is open if it is open in the solid torus and contains the boundary point `(1, 1)` whenever
it contains the core point `(1, 0)`. -/
def StickySolidTorus : Type := Circle × closedBall (0 : ℂ) 1

namespace StickySolidTorus

/-- A point of the solid torus, as a point of the sticky solid torus. -/
def ofProd (x : Circle × closedBall (0 : ℂ) 1) : StickySolidTorus := x

/-- A point of the sticky solid torus, as a point of the solid torus. -/
def toProd (y : StickySolidTorus) : Circle × closedBall (0 : ℂ) 1 := y

/-- The core point `(1, 0)` of the solid torus. -/
noncomputable def corePoint : Circle × closedBall (0 : ℂ) 1 := (1, ⟨0, mem_closedBall_self zero_le_one⟩)

/-- The boundary point `(1, 1)` of the solid torus. -/
noncomputable def outerPoint : Circle × closedBall (0 : ℂ) 1 :=
  (1, ⟨1, mem_closedBall_zero_iff.2 (by simp)⟩)

/-- The topology of the sticky solid torus: the open sets of the solid torus that contain the
boundary point `(1, 1)` whenever they contain the core point `(1, 0)`. -/
instance : TopologicalSpace StickySolidTorus where
  IsOpen U := IsOpen (ofProd ⁻¹' U) ∧ (ofProd corePoint ∈ U → ofProd outerPoint ∈ U)
  isOpen_univ := ⟨isOpen_univ, fun _ => mem_univ _⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun h => ⟨hU.2 h.1, hV.2 h.2⟩⟩
  isOpen_sUnion S hS := ⟨by
    rw [preimage_sUnion]
    exact isOpen_biUnion fun U hU => (hS U hU).1, fun ⟨U, hU, h⟩ => ⟨U, hU, (hS U hU).2 h⟩⟩

/-- The open sets of the sticky solid torus. -/
theorem isOpen_iff {U : Set StickySolidTorus} :
    IsOpen U ↔ IsOpen (ofProd ⁻¹' U) ∧ (ofProd corePoint ∈ U → ofProd outerPoint ∈ U) :=
  Iff.rfl

/-- The identity of the solid torus onto the sticky solid torus is continuous. -/
theorem continuous_ofProd : Continuous ofProd :=
  continuous_def.2 fun _ hU => hU.1

/-- The solid torus of half the thickness, `(a, w) ↦ (a, w / 2)`, as a map of the solid torus
into the sticky solid torus. -/
noncomputable def tube (x : Circle × closedBall (0 : ℂ) 1) : StickySolidTorus :=
  ofProd (solidTorusShrink x)

/-- The points of the thinner solid torus have distance at most `1/2` from the core circle. -/
theorem norm_tube_le (x : Circle × closedBall (0 : ℂ) 1) :
    ‖((toProd (tube x)).2 : ℂ)‖ ≤ 1 / 2 := by
  have h := mem_closedBall_zero_iff.1 x.2.2
  show ‖((solidTorusShrink x).2 : ℂ)‖ ≤ 1 / 2
  rw [norm_solidTorusShrink]
  linarith

/-- The boundary point `(1, 1)` does not lie in the thinner solid torus. -/
theorem tube_ne_outerPoint (x : Circle × closedBall (0 : ℂ) 1) : tube x ≠ ofProd outerPoint := by
  intro h
  have h1 := norm_tube_le x
  rw [h] at h1
  have h2 : ‖((toProd (ofProd outerPoint)).2 : ℂ)‖ = 1 := by
    show ‖(1 : ℂ)‖ = 1
    simp
  linarith

/-- The core point `(1, 0)` lies in the image of the open solid torus. -/
theorem corePoint_mem_image_tube : ofProd corePoint ∈ tube '' {x | ‖(x.2 : ℂ)‖ < 1} := by
  refine ⟨corePoint, ?_, Prod.ext rfl (Subtype.ext ?_)⟩
  · show ‖(0 : ℂ)‖ < 1
    simp
  · show (0 : ℂ) / 2 = 0
    simp

/-- The thinner solid torus is embedded in the sticky solid torus, as a closed subset. -/
theorem isClosedEmbedding_tube : IsClosedEmbedding tube := by
  have hc : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_ofProd.comp continuous_solidTorusShrink) injective_solidTorusShrink ?_
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff]
  refine ⟨?_, fun _ => ?_⟩
  · have h : ofProd ⁻¹' (tube '' C)ᶜ = (solidTorusShrink '' C)ᶜ := rfl
    rw [h]
    exact (hC.isCompact.image continuous_solidTorusShrink).isClosed.isOpen_compl
  · rintro ⟨x, -, hx⟩
    exact tube_ne_outerPoint x hx

/-- The image of the open solid torus is not open in the sticky solid torus: it contains the core
point `(1, 0)` and not the boundary point `(1, 1)`. -/
theorem not_isOpen_image_tube : ¬ IsOpen (tube '' {x | ‖(x.2 : ℂ)‖ < 1}) := by
  intro h
  obtain ⟨x, -, hx⟩ := h.2 corePoint_mem_image_tube
  exact tube_ne_outerPoint x hx

/-- The inclusion of the shell `1/2 ≤ |w| ≤ 1` of the solid torus into the sticky solid torus. -/
def shell (x : SolidTorusShell) : StickySolidTorus := ofProd x.1

/-- The shell carries its usual topology as a subspace of the sticky solid torus. -/
theorem isEmbedding_shell : IsEmbedding shell := by
  refine ⟨⟨le_antisymm (continuous_ofProd.comp continuous_subtype_val).le_induced ?_⟩,
    fun x y h => Subtype.ext h⟩
  intro s hs
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hs
  refine isOpen_induced_iff.2 ⟨{y | toProd y ∈ t ∧ 1 / 4 < ‖((toProd y).2 : ℂ)‖}, ⟨?_, ?_⟩, ?_⟩
  · exact ht.inter (isOpen_lt continuous_const
      (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
  · rintro ⟨-, h⟩
    have h0 : ‖((toProd (ofProd corePoint)).2 : ℂ)‖ = 0 := by
      show ‖(0 : ℂ)‖ = 0
      simp
    rw [h0] at h
    norm_num at h
  · ext x
    exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le (by norm_num) x.2⟩⟩

/-- The shell is the complement of the image of the open solid torus. -/
theorem range_shell : range shell = (tube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
  have himg : tube '' {x | ‖(x.2 : ℂ)‖ < 1} = {y | ‖((toProd y).2 : ℂ)‖ < 1 / 2} :=
    image_solidTorusShrink_lt
  rw [himg]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact not_lt.2 x.2
  · intro hy
    exact ⟨⟨toProd y, not_lt.1 hy⟩, rfl⟩

/-- The complement of the image of the open solid torus in the sticky solid torus is
homeomorphic to the shell `1/2 ≤ |w| ≤ 1` of the solid torus. -/
noncomputable def shellHomeomorph :
    SolidTorusShell ≃ₜ ↥(tube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
  isEmbedding_shell.toHomeomorph.trans (Homeomorph.setCongr range_shell)

/-- The complement of the image of the open solid torus in the sticky solid torus is a
3-manifold with boundary. -/
theorem isTopologicalManifold_compl_image_tube :
    TopManifold.IsTopologicalManifold 3 ↥(tube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
  isTopologicalManifold_solidTorusShell.of_homeomorph shellHomeomorph

/-- The image of the boundary torus consists of boundary points of the complement of the image
of the open solid torus. -/
theorem preimage_image_tube_subset_boundary :
    Subtype.val ⁻¹' (tube '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
      TopManifold.boundary 3 ↥(tube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
  rintro y ⟨z, hz, hzy⟩
  rw [← TopManifold.image_boundary shellHomeomorph]
  refine ⟨shellHomeomorph.symm y, ?_, shellHomeomorph.apply_symm_apply y⟩
  rw [boundary_solidTorusShell]
  have h1 : shell (shellHomeomorph.symm y) = (y : StickySolidTorus) :=
    congrArg Subtype.val (shellHomeomorph.apply_symm_apply y)
  have h2 : ‖((toProd (y : StickySolidTorus)).2 : ℂ)‖ = 1 / 2 := by
    rw [← hzy]
    show ‖((solidTorusShrink z).2 : ℂ)‖ = 1 / 2
    rw [norm_solidTorusShrink, show ‖(z.2 : ℂ)‖ = 1 from hz]
  rw [← h1] at h2
  exact Or.inr h2

/-- The complement of the image of the open solid torus in the sticky solid torus has a Dehn
filling along the image of the boundary torus and the image of the meridian `u ↦ (1, u)`. -/
theorem exists_isDehnFilling_compl_image_tube :
    ∃ (W : Type) (_ : TopologicalSpace W) (c : Circle → ↥(tube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ),
      (∀ u, (c u : StickySolidTorus) =
        tube (1, ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩)) ∧
      IsDehnFilling ↥(tube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
        (fun _ : Fin 1 => Subtype.val ⁻¹' (tube '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W := by
  have hinj : Function.Injective tube := isClosedEmbedding_tube.injective
  have := isTopologicalManifold_compl_image_tube.t2Space
  -- the boundary torus, parametrised with the meridian as first circle
  let φ : Circle × Circle → ↥(tube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := fun a =>
    ⟨tube (a.2, ⟨(a.1 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe a.1).le⟩),
      apply_mem_compl_image_of_norm_eq_one hinj (Circle.norm_coe a.1)⟩
  have hφ : IsClosedEmbedding φ := by
    refine Continuous.isClosedEmbedding
      ((isClosedEmbedding_tube.continuous.comp (by fun_prop)).subtype_mk _) ?_
    intro a b hab
    have h1 := hinj (congrArg Subtype.val hab)
    exact Prod.ext (Circle.ext (congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) h1))
      (congrArg Prod.fst h1)
  have hrange : range φ = Subtype.val ⁻¹' (tube '' {x | ‖(x.2 : ℂ)‖ = 1}) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, Circle.norm_coe a.1, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      exact ⟨(⟨(z.2 : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, z.1), Subtype.ext hzy⟩
  obtain ⟨W, tW, hW⟩ := exists_isDehnFilling (ι := Fin 1) (fun _ => φ) (fun _ => hφ)
    (fun i k hik => absurd (Subsingleton.elim i k) hik) isTopologicalManifold_compl_image_tube
    (fun _ => hrange ▸ preimage_image_tube_subset_boundary)
  rw [hrange] at hW
  exact ⟨W, tW, fun u => φ (u, 1), fun u => rfl, hW⟩

end StickySolidTorus

end Manifold3
