import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingCocycle
import Canon.Other.Proofs.Manifold.Triangulation.Smooth
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Convex.Contractible

/-!
# The linking values round a loop in a triangulation

Linking values of paths in the simplices, changed by a potential, add up round a loop made of
arcs in simplices to minus the linking number of the loop. Homotopic maps to the complement of a
link give them up to a potential.

## Main results

* `Canon.Link.exists_potential_of_homotopic`
* `Canon.Link.sum_linkingValues_loop`
-/

noncomputable section

open Set
open scoped Manifold unitInterval

namespace Canon.Link

variable (L : Link)

/-- The linking cocycles of homotopic maps differ on paths by a potential. -/
theorem exists_potential_of_homotopic {Y : Type} [TopologicalSpace Y]
    {F G : C(Y, ↥(L.sphereImage)ᶜ)} (h : F.Homotopic G) :
    ∃ χ : Y → Fin L.numComponents → ℤ, ∀ {a b : Y} (p : Path a b) i,
      L.linkingCocycle i (Hurewicz.pathSimplex (p.map G.continuous)) =
        L.linkingCocycle i (Hurewicz.pathSimplex (p.map F.continuous)) + χ b i - χ a i := by
  obtain ⟨H⟩ := h
  refine ⟨fun y i => L.linkingCocycle i (Hurewicz.pathSimplex (H.evalAt y)), fun {a b} p i => ?_⟩
  have h1 := L.linkingCocycle_homotopic i (Path.Homotopic.map_trans_evalAt H p)
  rw [linkingCocycle_trans, linkingCocycle_trans] at h1
  linarith [h1]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {T : SmoothTriangulation 3 M} {C : Finset (Fin T.numVertices)}

/-- The linking values of the arcs of a loop add up to minus its linking number. -/
theorem sum_linkingValues_loop (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (z w : ↥(T.simplex C)ᶜ) (γ : Path z w),
      (∀ l, (γ l : M) ∈ T.simplex s) → ∀ i, W z w i =
        -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) + θ w i - θ z i)
    (F : C(ℝ, ↥(T.simplex C)ᶜ)) (hF : ∀ s t, F s = F t ↔ ∃ m : ℤ, s = t + m)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, (e.symm (F t) : SphereThree) = toSphereThree (γ t))
    (i : Fin L.numComponents) (hd : AreDisjointLoops γ (L.curve i))
    {ι : Type*} [Fintype ι] (next : Equiv.Perm ι) (a b : ι → ℝ) (hab : ∀ j, a j ≤ b j)
    (hsum : ∑ j, (b j - a j) = 1) (hnext : ∀ j, F (b j) = F (a (next j)))
    (hseg : ∀ j, ∃ s ∈ T.complex.faces, ∀ t ∈ Icc (a j) (b j), (F t : M) ∈ T.simplex s) :
    ∑ j, W (F (a j)) (F (b j)) i = -Canon.linkingNumber hd := by
  let G : C(ℝ, ↥(L.sphereImage)ᶜ) := (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp F
  let K : ℝ → ℝ → ℤ := fun s t =>
    L.linkingCocycle i (Hurewicz.pathSimplex ((Path.segment s t).map G.continuous))
  have hK : ∀ r s t, K r s + K s t = K r t := fun r s t => by
    simp only [K]
    rw [← linkingCocycle_trans, ← Path.map_trans]
    exact L.linkingCocycle_homotopic i
      ((SimplyConnectedSpace.paths_homotopic _ (Path.segment r t)).map G)
  have hper : ∀ t (m : ℤ), G (t + m) = G t := fun t m =>
    congrArg e.symm ((hF _ _).2 ⟨m, rfl⟩)
  have hshift : ∀ s t (m : ℤ), K (s + m) (t + m) = K s t := fun s t m => by
    simp only [K]
    refine congrArg _ (ContinuousMap.ext fun u => ?_)
    show G (AffineMap.lineMap (s + m) (t + m) _) = G (AffineMap.lineMap s t _)
    refine Eq.trans ?_ (hper _ m)
    congr 1
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
    ring
  have hturn : K 0 1 = Canon.linkingNumber hd :=
    L.linkingCocycle_pathSimplex_eq_linkingNumber i _ hd fun t => by
      show (e.symm (F (AffineMap.lineMap (0 : ℝ) 1 (t : ℝ))) : SphereThree) = _
      rw [hγ, AffineMap.lineMap_apply_module]
      simp
  have hone : ∀ t, K t (t + 1) = Canon.linkingNumber hd := fun t => by
    have h1 := hK 0 t (t + 1)
    have h2 := hK 0 1 (t + 1)
    have h3 := hshift 0 t 1
    simp only [Int.cast_one, zero_add] at h3
    omega
  have hwind : ∀ (m : ℤ) t, K t (t + m) = m * Canon.linkingNumber hd := fun m t => by
    induction m using Int.induction_on generalizing t with
    | zero => simpa using hK t t t
    | succ m ih =>
      have h1 := hK t (t + ((m : ℤ) : ℝ)) (t + ((m : ℤ) : ℝ) + 1)
      rw [ih, hone] at h1
      rw [show t + (((m : ℤ) + 1 : ℤ) : ℝ) = t + ((m : ℤ) : ℝ) + 1 by push_cast; ring, ← h1]
      ring
    | pred m ih =>
      have h1 := hK t (t + (-(m : ℤ) - 1 : ℤ)) (t + (-(m : ℤ) : ℤ))
      have h2 := hone (t + (-(m : ℤ) - 1 : ℤ))
      rw [show t + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring] at h2
      rw [ih, h2] at h1
      linarith
  choose m hm using fun j => (hF _ _).1 (hnext j)
  have hsm : ∑ j, m j = 1 := by
    have h : ((∑ j, m j : ℤ) : ℝ) = 1 := by
      push_cast
      rw [← hsum, Finset.sum_sub_distrib, ← Equiv.sum_comp next a, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hm j]; ring
    exact_mod_cast h
  -- the value of an arc and the change of the potential
  have harc : ∀ j, W (F (a j)) (F (b j)) i =
      -(K 0 (a (next j)) - K 0 (a j) + m j * Canon.linkingNumber hd) +
        (θ (F (a (next j))) i - θ (F (a j)) i) := fun j => by
    obtain ⟨s, hs, hmem⟩ := hseg j
    rw [hW s hs _ _ ((Path.segment (a j) (b j)).map F.continuous) (fun l => hmem _ ?_) i]
    · have hval : L.linkingCocycle i (Hurewicz.pathSimplex
          (((Path.segment (a j) (b j)).map F.continuous).map e.symm.continuous)) =
          K (a j) (b j) := rfl
      rw [hval, hnext j]
      have h1 := hK 0 (a j) (b j)
      have h2 := hK 0 (a (next j)) (b j)
      have h3 := hwind (m j) (a (next j))
      rw [← hm j] at h3
      omega
    · show AffineMap.lineMap (a j) (b j) (l : ℝ) ∈ Icc (a j) (b j)
      rw [← segment_eq_Icc (hab j), segment_eq_image_lineMap]
      exact mem_image_of_mem _ l.2
  simp only [harc, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hsm, Equiv.sum_comp next fun j => K 0 (a j),
    Equiv.sum_comp next fun j => θ (F (a j)) i]
  ring

end Canon.Link

end
