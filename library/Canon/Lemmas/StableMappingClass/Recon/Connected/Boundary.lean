/-
Every point of the Deligne–Mumford spaces is joined to the boundary.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Hausdorff
import Canon.Lemmas.StableMappingClass.Recon.Connected.NoCompactComponent

/-!
# Paths to the boundary

Every nonempty clopen set of a space of stable curves other than the point `M̄_{0,3}` holds a
curve with a node: in genus `0` and `1` from `M̄_{0,4}` and `M̄_{1,1}`, in higher genus from the
spaces without marks, and with more marks by forgetting.  So in Deligne–Mumford data every point
is joined to the boundary, given compactness and local path connectedness.

## Main results

* `StableMappingClass.Recon.exists_nodes_of_isClopen`: the boundary is met everywhere.
* `StableMappingClass.Recon.exists_boundary_joined`: paths to the boundary.
-/

open Function Set Topology Filter StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- **The boundary is met everywhere**: a nonempty clopen set of a space of stable curves other
than the point `M̄_{0,3}` holds a curve with a node. -/
theorem exists_nodes_of_isClopen (hcompact : ∀ g n, CompactSpace (StableNodalCurve.Moduli g n))
    (hM : M.IsDeligneMumford) {g n : ℕ} (h : 3 < 3 * g + n)
    {V : Set (StableNodalCurve.Moduli g n)} (hV : IsClopen V) (hne : V.Nonempty) :
    ∃ C, StableNodalCurve.Moduli.mk C ∈ V ∧ C.nodes ≠ 0 := by
  induction n with
  | zero => exact have := hcompact g 0; exists_nodes_of_isClopen_zero (by omega) hV hne
  | succ n ih =>
    by_cases hn : 3 < 3 * g + n
    · obtain ⟨e, -, -, -, -, hforget, -⟩ := hM
      have := hcompact g (n + 1)
      have := t2Space g n
      have hg : 2 < 2 * g + n := by omega
      exact Moduli.exists_nodes_of_isClopen hg
        (p := fun z => e g n (M.forget hg ((e g (n + 1)).symm z)))
        ((e g n).continuous.comp ((map_continuous _).comp (e g (n + 1)).symm.continuous))
        (fun C' C h => hforget g n hg C' C h) (fun W hW hWne => ih hn hW hWne) hV hne
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 ∨ g = 1 ∧ n = 0 := by omega
      · exact exists_nodes_of_isClopen_zero_four (dense_smooth exists_modelFamily) hV hne
      · exact exists_nodes_of_isClopen_one_one (dense_smooth exists_modelFamily) hV hne

/-- **Paths to the boundary**: in Deligne–Mumford data every point of a space other than the point
`M(0, 3)` is joined to a point of the boundary. -/
theorem exists_boundary_joined (hcompact : ∀ g n, CompactSpace (StableNodalCurve.Moduli g n))
    (hlpc : ∀ g n, LocallyPathConnectedSpace (StableNodalCurve.Moduli g n))
    (hM : M.IsDeligneMumford) {g n : ℕ} (h : 3 < 3 * g + n) (x : M.space g n) :
    ∃ y ∈ M.toModularGluingData.boundary g n, Joined y x := by
  have hbd : ∀ V : Set (StableNodalCurve.Moduli g n), IsClopen V → V.Nonempty →
      ∃ C, StableNodalCurve.Moduli.mk C ∈ V ∧ C.nodes ≠ 0 := fun V hV hne =>
    exists_nodes_of_isClopen hcompact hM h hV hne
  obtain ⟨e, hrel, hsep, hnonsep, -⟩ := hM
  have := hlpc g n
  exact Moduli.exists_boundary_joined M e
    (mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep) hbd x

end StableMappingClass.Recon
