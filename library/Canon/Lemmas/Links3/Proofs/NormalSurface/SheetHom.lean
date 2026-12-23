import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.FurtherNotions.SimplicialCocycle
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.SheetHom
import Canon.Published3.SimplicialComplex.CocycleHom
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.ListComplex

/-!
# The homomorphism of a listed cocycle

A proof about normal surfaces lists the values mod 2 of a cocycle on the pairs of labels of a
complex and defines from them a homomorphism of the fundamental group, through the edge group.  It
is the official homomorphism of this cocycle.

## Main results

* `Published3.Links.SheetHom.exists_isCocycleHom_sheetHom`: the homomorphisms agree.
-/

open NormalSurfaces.Conjugacy NormalSurfaces.Haken Manifold3 Published2

namespace Published3.Links.SheetHom

variable {d : ℕ × List (List ℕ)} {s : List ℕ}

/-- The transport of a listed cocycle along a straight path between two vertices. -/
theorem sheetTransport_toFun (hs : isCocycleList d s = true) {a b : Fin (d.1 + 1)}
    {y z : tetrahedraSpace d} {γ : Path y z} (hγ : ∀ t : unitInterval,
      (γ t).1 = (1 - t : ℝ) • Pi.single a 1 + (t : ℝ) • Pi.single b 1) :
    (sheetTransport hs).toFun γ = .ofAdd (bitFun (d.1 + 1) s a b) := by
  obtain ⟨l, hl, hlm⟩ := exists_member (γ ⟨1 / 2, by norm_num, by norm_num⟩)
  have hp : ∀ i j : Fin (d.1 + 1), (0 : ℝ) ≤ (Pi.single i 1 : Fin (d.1 + 1) → ℝ) j := fun i j => by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have ha : (a : ℕ) ∈ l := hlm a (ne_of_gt (by
    rw [hγ]
    have := hp b a
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    linarith))
  have hb : (b : ℕ) ∈ l := hlm b (ne_of_gt (by
    rw [hγ]
    have := hp a b
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    linarith))
  have htop : ∀ t, topLabel (γ t) = a ∨ topLabel (γ t) = b := fun t => by
    by_contra! h
    have h1 := topLabel_pos (γ t)
    rw [hγ] at h1
    simp [h.1, h.2] at h1
  have hmem : ∀ t, (topLabel (γ t) : ℕ) ∈ l := fun t => (htop t).elim (· ▸ ha) (· ▸ hb)
  have hend : ∀ {w : tetrahedraSpace d} {i : Fin (d.1 + 1)},
      (w : Fin (d.1 + 1) → ℝ) = Pi.single i 1 → topLabel w = i := fun {w i} hw => by
    by_contra h
    have h1 := topLabel_pos w
    rw [hw, Pi.single_eq_of_ne h] at h1
    exact lt_irrefl _ h1
  have h := mul_sheetTransport hs γ (fun t => bitFun (d.1 + 1) s a (topLabel (γ t)))
    fun t => .of_forall fun u => (bitFun_add_of_mem hs hl ha (hmem t) (hmem u)).symm
  have h0 : topLabel (γ 0) = a := hend (by simpa using hγ 0)
  have h1 : topLabel (γ 1) = b := hend (by simpa using hγ 1)
  rwa [h0, h1, left_eq_add.1 (bitFun_add_of_mem hs hl ha ha ha).symm, ofAdd_zero, one_mul] at h

/-- **The homomorphism of a listed cocycle** is the official one: the listed values are those of an
official cocycle on the complex of the list, whose polyhedron is the space of the list, and the
homomorphism is that of this cocycle. -/
theorem exists_isCocycleHom_sheetHom (hs : isCocycleList d s = true) :
    ∃ c : SimplicialCocycle (listComplex d).toPreAbstractSimplicialComplex.addSingletons
        (Multiplicative (ZMod 2)),
      (∀ a b : Fin (d.1 + 1), {Pi.single a 1, Pi.single b 1} ∈ (listComplex d).faces →
        c (Pi.single a 1) (Pi.single b 1) = .ofAdd (bitFun (d.1 + 1) s a b)) ∧
      ∀ x : (listComplex d).space, IsCocycleHom c ((sheetHom hs
        (Homeomorph.setCongr (space_listComplex d) x)).comp
          (FundamentalGroup.map
            ⟨_, (Homeomorph.setCongr (space_listComplex d)).continuous⟩ x)) := by
  classical
  have hinv : Function.LeftInverse (Function.invFun Canon.unitVertex)
      (Canon.unitVertex : Fin (d.1 + 1) → Fin (d.1 + 1) → ℝ) :=
    Function.leftInverse_invFun Canon.unitVertex.injective
  let b (x y : Fin (d.1 + 1) → ℝ) : ZMod 2 :=
    bitFun (d.1 + 1) s (Function.invFun Canon.unitVertex x) (Function.invFun Canon.unitVertex y)
  have hb : ∀ t ∈ (listComplex d).faces, ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, b x y + b y z = b x z := by
    intro t ht x hx y hy z hz
    obtain ⟨r, rfl⟩ := exists_map_eq_of_mem_faces d ht
    obtain ⟨-, l, hl, hr⟩ := (mem_faces_listComplex d).1 ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hz
    simp only [b, hinv _]
    exact bitFun_add_of_mem hs hl (hr i hi) (hr j hj) (hr k hk)
  obtain ⟨c, hc, -⟩ := (SimplicialCocycle.existsUnique_iff
    (K := (listComplex d).toPreAbstractSimplicialComplex.addSingletons)
    (z := fun x y => Multiplicative.ofAdd (if {x, y} ∈ (listComplex d).faces then b x y else 0))).2
      (by
    rintro t (ht | ⟨v, rfl⟩) x hx y hy z hz
    · have pair {x y} (hx : x ∈ t) (hy : y ∈ t) : {x, y} ∈ (listComplex d).faces :=
        (listComplex d).down_closed ht (by simp [Finset.insert_subset_iff, hx, hy]) (by simp)
      rw [if_pos (pair hx hy), if_pos (pair hy hz), if_pos (pair hx hz)]
      exact congrArg Multiplicative.ofAdd (hb t ht x hx y hy z hz)
    · obtain rfl := Finset.mem_singleton.1 hx
      obtain rfl := Finset.mem_singleton.1 hy
      obtain rfl := Finset.mem_singleton.1 hz
      split_ifs with h
      · exact congrArg Multiplicative.ofAdd (hb _ h _ (by simp) _ (by simp) _ (by simp))
      · rfl)
  have hc' : ∀ i j : Fin (d.1 + 1), {Pi.single i 1, Pi.single j 1} ∈ (listComplex d).faces →
      c (Pi.single i 1) (Pi.single j 1) = .ofAdd (bitFun (d.1 + 1) s i j) := fun i j h => by
    rw [hc _ _ (Or.inl h), if_pos h]
    exact congrArg Multiplicative.ofAdd (congrArg₂ (bitFun _ s) (hinv i) (hinv j))
  refine ⟨c, hc', fun x => ⟨(sheetTransport hs).comap
    ⟨_, (Homeomorph.setCongr (space_listComplex d)).continuous⟩, fun u v huv y z γ hγ => ?_,
    fun γ => sheetHom_mk hs _⟩⟩
  obtain ⟨r, hr⟩ := exists_map_eq_of_mem_faces d huv
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hr.superset (by simp) : u ∈ r.map _)
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 (hr.superset (by simp) : v ∈ r.map _)
  exact (sheetTransport_toFun hs fun t => (hγ t).trans (AffineMap.lineMap_apply_module _ _ _)).trans
    (hc' i j huv).symm

end Published3.Links.SheetHom
