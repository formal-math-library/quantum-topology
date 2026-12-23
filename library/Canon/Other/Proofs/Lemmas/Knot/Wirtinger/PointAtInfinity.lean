import Canon.Other.Proofs.Knot.Sphere.KnotGroup
import Canon.Other.Proofs.Lemmas.Topology.RemovePoint

/-!
# The point at infinity and the group of a link

The complement of a link in space and the complement of its image in the sphere differ by one
point. Loops and homotopies of loops can be moved off that point, so the inclusion is an
isomorphism of fundamental groups.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

namespace Link

variable (L : Link)

/-- A map to the complement of the sphere image of a link that misses the north pole is a map to
the complement of the link in space. -/
theorem exists_complementMap_comp {X : Type*} [TopologicalSpace X]
    (g : C(X, ↥(L.sphereImage)ᶜ)) (hg : ∀ x, (g x : SphereThree) ≠ SphereThree.northPole) :
    ∃ g' : C(X, ↥L.complement), L.complementMap.comp g' = g := by
  refine ⟨⟨fun x => ⟨ofSphereThree (g x), fun h =>
      (g x).2 ⟨_, h, toSphereThree_ofSphereThree (hg x)⟩⟩,
    (continuousOn_ofSphereThree.comp_continuous (continuous_subtype_val.comp g.continuous)
      hg).subtype_mk _⟩, ?_⟩
  ext1 x
  exact Subtype.ext (toSphereThree_ofSphereThree (hg x))

theorem complementMap_injective : Function.Injective L.complementMap := fun _ _ e =>
  Subtype.ext (toSphereThree_injective (congrArg Subtype.val e))

/-- The point at infinity does not change the group of a link: the inclusion of the complement in
space into the complement in the sphere is an isomorphism of fundamental groups. -/
theorem bijective_map_complementMap (x : ↥L.complement) :
    Function.Bijective (FundamentalGroup.map L.complementMap x) := by
  have hN : ∀ y : ↥L.complement, (L.complementMap y : SphereThree) ≠ SphereThree.northPole :=
    fun y => toSphereThree_ne_northPole _
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  constructor
  · intro a b e
    induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction b using Path.Homotopic.Quotient.ind with | mk q => ?_
    obtain ⟨F⟩ := (Path.Homotopic.Quotient.eq.1 e :
      (p.map L.complementMap.continuous).Homotopic (q.map L.complementMap.continuous))
    let A : Set (I × I) := {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}
    have hA : IsClosed A :=
      ((isClosed_eq continuous_fst continuous_const).union
        ((isClosed_eq continuous_fst continuous_const).union
          ((isClosed_eq continuous_snd continuous_const).union
            (isClosed_eq continuous_snd continuous_const))))
    have hFA : ∀ z ∈ A, ∃ y, F z = L.complementMap y := by
      rintro ⟨s, t⟩ (rfl | rfl | rfl | rfl)
      · exact ⟨p t, F.apply_zero t⟩
      · exact ⟨q t, F.apply_one t⟩
      · exact ⟨x, F.source s⟩
      · exact ⟨x, F.target s⟩
    obtain ⟨g, hg, ⟨G⟩⟩ := exists_homotopicRel_forall_ne (X := I × I)
      (V := ℝ × ℝ) (by simp [hdim]) ⟨fun z => ((z.1 : ℝ), (z.2 : ℝ)), by fun_prop⟩
      ⟨fun v => (Set.projIcc 0 1 zero_le_one v.1, Set.projIcc 0 1 zero_le_one v.2), by fun_prop⟩
      (fun z => Prod.ext (Set.projIcc_val zero_le_one z.1) (Set.projIcc_val zero_le_one z.2))
      L.isClosed_sphereImage.isOpen_compl F.toHomotopy.toContinuousMap SphereThree.northPole hA
      (fun z hz => by obtain ⟨y, hy⟩ := hFA z hz; exact fun h => hN y (hy ▸ h))
    have hgA : ∀ z ∈ A, g z = F z := fun z hz =>
      (G.eq_snd 1 hz).symm.trans (by simpa using G.eq_fst 1 hz)
    obtain ⟨g', hg'⟩ := L.exists_complementMap_comp g hg
    have hg'A : ∀ z ∈ A, ∀ y, F z = L.complementMap y → g' z = y := fun z hz y hy =>
      L.complementMap_injective
        (((congrArg (fun k : C(I × I, _) => k z) hg').trans (hgA z hz)).trans hy)
    refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
      ⟨⟨⟨g', fun t => hg'A (0, t) (Or.inl rfl) _ (F.apply_zero t),
        fun t => hg'A (1, t) (Or.inr (Or.inl rfl)) _ (F.apply_one t)⟩, fun s t ht => ?_⟩⟩)
    rcases ht with rfl | rfl
    · exact (hg'A (s, 0) (Or.inr (Or.inr (Or.inl rfl))) x (F.source s)).trans p.source.symm
    · exact (hg'A (s, 1) (Or.inr (Or.inr (Or.inr rfl))) x (F.target s)).trans p.target.symm
  · intro a
    induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
    obtain ⟨g, hg, hpg⟩ := exists_homotopicRel_forall_ne (X := I) (V := ℝ)
      (A := ({0, 1} : Set I))
      (by simp [hdim]) ⟨fun t => (t : ℝ), continuous_subtype_val⟩
      ⟨_, continuous_projIcc (h := zero_le_one)⟩ (fun t => Set.projIcc_val zero_le_one t)
      L.isClosed_sphereImage.isOpen_compl p.toContinuousMap SphereThree.northPole
      ((Set.toFinite _).isClosed)
      (by rintro t (rfl | rfl) <;> simp [hN x])
    obtain ⟨g', hg'⟩ := L.exists_complementMap_comp g hg
    obtain ⟨G⟩ := hpg
    have hend : ∀ t ∈ ({0, 1} : Set I), g' t = x := fun t ht => L.complementMap_injective <| by
      refine (congrArg (fun k : C(I, _) => k t) hg').trans ?_
      rw [← G.eq_snd 1 ht, G.eq_fst 1 ht]
      rcases ht with rfl | rfl <;> simp
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ⟨g', hend 0 (by simp), hend 1 (by simp)⟩), congrArg FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.eq.2 ?_)⟩
    have e : g = L.complementMap.comp g' := hg'.symm
    subst e
    exact ⟨G.symm⟩

end Link

end Canon

end
