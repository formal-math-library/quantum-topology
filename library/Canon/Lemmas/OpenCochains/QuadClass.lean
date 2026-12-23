/-
The class of the origin of `ℂ × ℂ` on the fibres and under linear changes of coordinates.
-/
import Canon.Lemmas.OpenCochains.Double
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.Module.Equiv

/-!
# The class of the origin of `ℂ × ℂ`

On `(X × ℂ) × ℂ` a class of degree four of the pair with the points off the zero section is
determined by its restrictions to the fibres, and the class of the origin of `ℂ × ℂ` does not
change under a complex linear automorphism, since these form a path-connected group.

## Main results

* `OpenCochains.eq_of_forall_doubleFibre`.
* `OpenCochains.map_linear_quadClass`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- The inclusion of a fibre of `(X × ℂ) × ℂ`. -/
def doubleFibre (x : X) : C(ℂ × ℂ, (X × ℂ) × ℂ) := ⟨fun z => ((x, z.1), z.2), by fun_prop⟩

/-- The inclusion of a fibre respects the points off the zero section. -/
theorem mapsTo_doubleFibre (x : X) : MapsTo (doubleFibre x) offQuad (offDouble X) :=
  fun _ hz => hz

/-- A point is off the origin when it is not zero. -/
theorem mem_offQuad_iff {p : ℂ × ℂ} : p ∈ offQuad ↔ p ≠ 0 := by
  rw [offQuad_eq]
  rfl

/-- The double class restricts to the class of the origin on each fibre. -/
theorem map_doubleFibre_doubleClass (x : X) :
    relativeCohomology.map R R 4 (doubleFibre x) (mapsTo_doubleFibre x) (doubleClass R X) =
      quadClass R :=
  relativeCohomology.map_map_of_comp_eq_id R R 4 (doubleCoords X) (doubleFibre x)
    mapsTo_doubleCoords (mapsTo_doubleFibre x) rfl (quadClass R)

variable {R}

/-- A multiple of the class of the origin is zero only for the zero scalar. -/
theorem eq_zero_of_smul_quadClass {r : R} (h : r • quadClass R = 0) : r = 0 := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (doubleClass R Unit)
  have hu : r • (Submodule.Quotient.mk η :
      relativeCohomology R ((Unit × ℂ) × ℂ) R (offDouble Unit) 4) = 0 := by
    rw [hη, doubleClass, ← map_smul]
    exact (congrArg (relativeCohomology.map R R 4 (doubleCoords Unit) mapsTo_doubleCoords) h).trans
      (map_zero _)
  rw [← Submodule.Quotient.mk_smul, relativeCohomology.mk_eq_zero_iff] at hu
  obtain ⟨b, hb, hbd⟩ := mem_relativeCoboundaries_succ_iff.1 hu
  have hconst : singularCoboundary R Unit R 0 (fun _ => r) = 0 := by
    funext σ
    rw [singularCoboundary_zero_apply]
    exact sub_self r
  obtain ⟨y, hy⟩ := CochainSystem.injective_of_isExactAt_cone (quadHom (doubleProj Unit) η)
    (isExactAt_cone_double η hη 3) (n := 2)
    (a := (⟨fun _ => r, mem_relativeCochains_empty _⟩ :
      relativeCochains R Unit R (∅ : Set Unit) 0)) (b := ⟨b, hb⟩)
    (U := univ)
    (mem_pairVanish_univ_iff.2 hconst) (mem_pairVanish_univ_iff.2 (sub_eq_zero.2 (by
      change cochainCupAux (LinearMap.mul R R) 0 4 4
          (singularCochainMap R R 0 (doubleProj Unit) fun _ => r)
          η.1 = singularCoboundary R ((Unit × ℂ) × ℂ) R 3 b
      rw [hbd]
      exact funext fun s => cochainCupAux_one_const r _ s)))
  have h0 : (fun _ => r : singularCochain Unit R 0) - 0 = 0 := mem_pairVanish_univ_iff.1 hy
  rw [sub_zero] at h0
  exact congrFun h0 (SingularSimplex.vertexAt ())

/-- Every class of degree four of `ℂ × ℂ` relative to the complement of the origin is a multiple of
the class of the origin. -/
theorem exists_eq_smul_quadClass (c : relativeCohomology ℤ (ℂ × ℂ) ℤ offQuad 4) :
    ∃ r : ℤ, c = r • quadClass ℤ := by
  obtain ⟨χ, hχ⟩ := Submodule.Quotient.mk_surjective _
    (relativeCohomology.map ℤ ℤ 4 (doubleCoords Unit) mapsTo_doubleCoords c)
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (doubleClass ℤ Unit)
  obtain ⟨a, e, ha, he⟩ := CochainSystem.surjective_of_isExactAt_cone
    (quadHom (doubleProj Unit) η) (n := 3)
    (isExactAt_cone_double η hη 4) (c := ⟨χ.1, χ.2.1⟩) (mem_pairVanish_univ_iff.2 χ.2.2)
  have hχ' : χ.1 = cochainCupAux (LinearMap.mul ℤ ℤ) 0 4 4
      (singularCochainMap ℤ ℤ 0 (doubleProj Unit) a.1) η.1 +
        singularCoboundary ℤ ((Unit × ℂ) × ℂ) ℤ 3 e.1 := by
    have h := mem_pairVanish_univ_iff.1 he
    change χ.1 - _ - _ = 0 at h
    rwa [sub_sub, sub_eq_zero] at h
  refine ⟨a.1 (SingularSimplex.vertexAt ()), ?_⟩
  set r := a.1 (SingularSimplex.vertexAt ())
  have hc : singularCochainMap ℤ ℤ 0 (doubleProj Unit) a.1 = fun _ => r := by
    rw [show a.1 = functionCochain ℤ fun _ : Unit => r from funext fun v => by
      obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt v
      rw [functionCochain_vertexAt], singularCochainMap_functionCochain]
    rfl
  have key : relativeCohomology.map ℤ ℤ 4 (doubleCoords Unit) mapsTo_doubleCoords c =
      r • doubleClass ℤ Unit := by
    rw [← hχ, ← hη, ← Submodule.Quotient.mk_smul]
    refine (relativeCohomology.mk_eq_mk_iff _ _).2 (mem_relativeCoboundaries_succ_iff.2
      ⟨e.1, e.2, ?_⟩)
    change _ = χ.1 - r • η.1
    rw [hχ', hc, show cochainCupAux (LinearMap.mul ℤ ℤ) 0 4 4 (fun _ => r) η.1 = r • η.1 from
      funext fun s => cochainCupAux_one_const _ _ s]
    abel
  have h := congrArg (relativeCohomology.map ℤ ℤ 4 (doubleFibre (X := Unit) ())
    (mapsTo_doubleFibre ())) key
  rw [map_smul, map_doubleFibre_doubleClass] at h
  exact (relativeCohomology.map_map_of_comp_eq_id ℤ ℤ 4 (doubleCoords Unit) (doubleFibre ())
    mapsTo_doubleCoords (mapsTo_doubleFibre ()) rfl c).symm.trans h

/-- A class of degree four of the pair is zero when it is zero on every fibre. -/
theorem eq_zero_of_forall_doubleFibre
    (c : relativeCohomology R ((X × ℂ) × ℂ) R (offDouble X) 4)
    (h : ∀ x, relativeCohomology.map R R 4 (doubleFibre x) (mapsTo_doubleFibre x) c = 0) :
    c = 0 := by
  obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (doubleClass R X)
  obtain ⟨a, e, ha, he⟩ := CochainSystem.surjective_of_isExactAt_cone
    (quadHom (doubleProj X) η) (n := 3)
    (isExactAt_cone_double η hη 4) (c := ⟨χ.1, χ.2.1⟩) (mem_pairVanish_univ_iff.2 χ.2.2)
  have hχ : χ.1 = cochainCupAux (LinearMap.mul R R) 0 4 4
      (singularCochainMap R R 0 (doubleProj X) a.1) η.1 +
        singularCoboundary R ((X × ℂ) × ℂ) R 3 e.1 := by
    have h := mem_pairVanish_univ_iff.1 he
    change χ.1 - _ - _ = 0 at h
    rwa [sub_sub, sub_eq_zero] at h
  have ha0 : a.1 = 0 := by
    funext v
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt v
    refine eq_zero_of_smul_quadClass (R := R) ?_
    rw [← map_doubleFibre_doubleClass R x, ← hη, ← map_smul, ← h x, ← Submodule.Quotient.mk_smul]
    refine (relativeCohomology.mk_eq_mk_iff _ _).2 (mem_relativeCoboundaries_succ_iff.2
      ⟨-singularCochainMap R R 3 (doubleFibre x) e.1, neg_mem
        (singularCochainMap_mem_relativeCochains_of_mapsTo R R 3 _ (mapsTo_doubleFibre x) e.2),
        ?_⟩)
    change _ = singularCochainMap R R 4 (doubleFibre x)
        ((a.1 (SingularSimplex.vertexAt x) : R) • η.1) -
      singularCochainMap R R 4 (doubleFibre x) χ.1
    have hc : singularCochainMap R R 0 (doubleFibre x)
        (singularCochainMap R R 0 (doubleProj X) a.1) =
          fun _ => a.1 (SingularSimplex.vertexAt x) := by
      rw [show a.1 = functionCochain R fun y => a.1 (SingularSimplex.vertexAt y) from
        funext fun v => by
          obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt v
          rw [functionCochain_vertexAt], singularCochainMap_functionCochain,
        singularCochainMap_functionCochain, functionCochain_vertexAt]
      rfl
    rw [hχ, map_add, map_smul, singularCochainMap_cochainCupAux, hc,
      singularCochainMap_singularCoboundary, map_neg,
      show cochainCupAux (LinearMap.mul R R) 0 4 4 (fun _ => a.1 (SingularSimplex.vertexAt x))
        (singularCochainMap R R 4 (doubleFibre x) η.1) =
          a.1 (SingularSimplex.vertexAt x) • singularCochainMap R R 4 (doubleFibre x) η.1 from
        funext fun s => cochainCupAux_one_const _ _ s]
    abel
  rw [relativeCohomology.mk_eq_zero_iff]
  refine mem_relativeCoboundaries_succ_iff.2 ⟨e.1, e.2, ?_⟩
  rw [hχ, ha0, map_zero, map_zero, LinearMap.zero_apply, zero_add]

/-- A class of degree four of the pair is determined by its restrictions to the fibres. -/
theorem eq_of_forall_doubleFibre (c d : relativeCohomology R ((X × ℂ) × ℂ) R (offDouble X) 4)
    (h : ∀ x, relativeCohomology.map R R 4 (doubleFibre x) (mapsTo_doubleFibre x) c =
      relativeCohomology.map R R 4 (doubleFibre x) (mapsTo_doubleFibre x) d) : c = d :=
  sub_eq_zero.1 (eq_zero_of_forall_doubleFibre _ fun x => by rw [map_sub, h x, sub_self])

/-- An injective linear map respects the points off the origin. -/
theorem mapsTo_linear_offQuad {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} (hL : Function.Injective L) :
    MapsTo (L : C(ℂ × ℂ, ℂ × ℂ)) offQuad offQuad := fun _ hz =>
  mem_offQuad_iff.2 fun h => mem_offQuad_iff.1 hz (hL (h.trans (map_zero L).symm))

/-- The scalars at which the segment from the identity to a map is not injective are finite. -/
theorem finite_not_injective_lineMap (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :
    {s | ∃ v : ℂ × ℂ, v ≠ 0 ∧ ((1 : ℂ) - s) • v + s • L v = 0}.Finite := by
  refine (((Module.End.finite_hasEigenvalue L.toLinearMap).image
    fun μ : ℂ => (1 - μ)⁻¹).insert 0).subset ?_
  rintro s ⟨v, hv, hsv⟩
  rcases eq_or_ne s 0 with rfl | hs
  · exact mem_insert _ _
  refine mem_insert_of_mem _ ⟨(s - 1) / s, ?_, ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hv⟩
    have h : s • L v = (s - 1) • v := by
      rw [← sub_eq_zero, ← hsv, sub_smul, sub_smul, one_smul]
      abel
    change L v = ((s - 1) / s) • v
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · field_simp
    ring

variable (R) in
/-- **The class of the origin is invariant under linear automorphisms.** -/
theorem map_linear_quadClass {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} (hL : Function.Injective L)
    (h : MapsTo (L : C(ℂ × ℂ, ℂ × ℂ)) offQuad offQuad) :
    relativeCohomology.map R R (2 + 2) (L : C(ℂ × ℂ, ℂ × ℂ)) h (quadClass R) = quadClass R := by
  set bad := {s | ∃ v : ℂ × ℂ, v ≠ 0 ∧ ((1 : ℂ) - s) • v + s • L v = 0}
  have hpc : IsPathConnected badᶜ :=
    (finite_not_injective_lineMap L).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 1 (fun ⟨v, hv, hsv⟩ => hv (hL (by simpa using hsv)))
    0 (fun ⟨v, hv, hsv⟩ => hv (by simpa using hsv))
  refine (LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy R R (2 + 2)
    (g := ContinuousMap.id (ℂ × ℂ)) h (mapsTo_id _)
    ⟨fun q => (1 - γ q.1) • q.2 + γ q.1 • L q.2, by fun_prop⟩
    (fun z => by simp) (fun z => by simp)
    (fun t _ hz => mem_offQuad_iff.2 fun hq =>
      hγ t ⟨_, mem_offQuad_iff.1 hz, hq⟩)) _).trans ?_
  exact LinearMap.congr_fun
    (relativeCohomology.map_id R R offQuad (2 + 2) (mapsTo_id _)) _

end OpenCochains
