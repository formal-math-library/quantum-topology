/-
Outer classes of a surface group that fix its second homology.
-/
import Canon.GroupTheory.OuterHomology
import Canon.Lemmas.Surface.GroupSecondHomology
import Mathlib.GroupTheory.Index

/-!
# The sign of an automorphism on the second homology of a surface group

If the second homology of a group isomorphic to a surface group of positive genus is cyclic, it
is infinite cyclic, each automorphism acts on it by a sign, and the outer classes of sign `+1`
form a subgroup of index two.

## Main results

* `Surface.nonempty_iso_secondHomology`
* `Surface.index_secondHomologyFixing`
* `OuterMulAut.mk_mem_secondHomologyFixing_iff_mem`
-/

open CategoryTheory groupHomology

noncomputable section

namespace OuterMulAut

variable {G : Type} [Group G]

/-- An automorphism fixes second homology exactly when its outer class does. -/
theorem mk_mem_secondHomologyFixing_iff_mem (φ : MulAut G) :
    (QuotientGroup.mk φ : OuterMulAut G) ∈ secondHomologyFixing G ↔
      φ ∈ MulAut.secondHomologyFixing G := by
  refine ⟨?_, fun h => ⟨φ, h, rfl⟩⟩
  rintro ⟨ψ, hψ, h⟩
  obtain ⟨c, hc⟩ := MonoidHom.mem_range.1 ((QuotientGroup.eq).1 h)
  have : φ = ψ * MulAut.conj c := by rw [hc]; group
  exact this ▸ mul_mem hψ ((mapCycles₂_comp_H2π_eq_iff _).2 (map_conj_eq_id c))

/-- An automorphism fixes second homology exactly when it induces the identity. -/
theorem _root_.MulAut.mem_secondHomologyFixing_iff (φ : MulAut G) :
    φ ∈ MulAut.secondHomologyFixing G ↔
      map (φ : G ≃* G).toMonoidHom (trivialResHom _) 2 =
        𝟙 (groupHomology (Rep.trivial ℤ G ℤ) 2) :=
  mapCycles₂_comp_H2π_eq_iff _

end OuterMulAut

namespace Surface

variable {G : Type} [Group G] {g : ℕ}

/-- The value of an image cycle. -/
private theorem homPairing_mapCycles₂ {H : Type} [Group H] (A B : H →* Multiplicative ℤ)
    (f : G →* H) (z : cycles₂ (Rep.trivial ℤ G ℤ)) :
    homPairing A B (mapCycles₂ f (trivialResHom f) z).1 = homPairing (A.comp f) (B.comp f) z.1 := by
  rw [coe_mapCycles₂, ← homPairing_mapDomain]
  refine congrArg _ ?_
  induction z.1 using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add, hu, hv]
    exact Finsupp.mapDomain_add.symm
  | single p n => simp [trivialResHom, Finsupp.mapDomain_single]

/-- A generating class with two values of the pairing. -/
private theorem exists_generator (hg : 1 ≤ g) (e : PresentedGroup {surfaceRelator g} ≃* G)
    (u : groupHomology (Rep.trivial ℤ G ℤ) 2) (hu : ∀ c, ∃ k : ℤ, k • u = c) :
    ∃ v : groupHomology (Rep.trivial ℤ G ℤ) 2, Function.Bijective (fun k : ℤ => k • v) ∧
      ∃ φ : MulAut G, map (φ : G ≃* G).toMonoidHom (trivialResHom _) 2 v = -v := by
  obtain ⟨z, A, B, φ, h1, h2⟩ := exists_cycle_homPairing_eq_one hg
  let A' := A.comp e.symm.toMonoidHom
  let B' := B.comp e.symm.toMonoidHom
  let z' := mapCycles₂ e.toMonoidHom (trivialResHom e.toMonoidHom) z
  have hval : ∀ C D : G →* Multiplicative ℤ, homPairing C D z'.1 =
      homPairing (C.comp e.toMonoidHom) (D.comp e.toMonoidHom) z.1 := fun C D =>
    homPairing_mapCycles₂ C D _ z
  have hz : homPairing A' B' z'.1 = 1 := by
    rw [hval]
    convert h1 using 3 <;> ext x <;> simp [A', B']
  obtain ⟨w, rfl⟩ : ∃ w, H2π _ w = u := H2_induction_on u fun x => ⟨x, rfl⟩
  obtain ⟨m, hm⟩ := hu (H2π _ z')
  have hmw : m * homPairing A' B' w.1 = 1 := by
    rw [← hz, ← homPairing_eq_of_H2π_eq A' B' ((map_zsmul _ m w).trans hm)]
    simp
  refine ⟨H2π _ z', ⟨fun k l hkl => ?_, fun c => ?_⟩, (MulAut.congr e) φ, ?_⟩
  · have h := homPairing_eq_of_H2π_eq A' B' (z := k • z') (z' := l • z')
      ((map_zsmul _ k z').trans (hkl.trans (map_zsmul _ l z').symm))
    simpa [hz] using h
  · obtain ⟨k, rfl⟩ := hu c
    refine ⟨k * homPairing A' B' w.1, ?_⟩
    show (k * homPairing A' B' w.1) • H2π _ z' = _
    rw [← hm, ← mul_zsmul, mul_assoc, mul_comm (homPairing A' B' w.1) m, hmw, mul_one]
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, k • H2π _ z' = H2π _ (mapCycles₂
        ((MulAut.congr e) φ : G ≃* G).toMonoidHom (trivialResHom _) z') := by
      obtain ⟨j, hj⟩ := hu (H2π _ (mapCycles₂
        ((MulAut.congr e) φ : G ≃* G).toMonoidHom (trivialResHom _) z'))
      refine ⟨j * homPairing A' B' w.1, ?_⟩
      rw [← hj, ← hm, ← mul_zsmul, mul_assoc, mul_comm (homPairing A' B' w.1) m, hmw, mul_one]
    have h := homPairing_eq_of_H2π_eq A' B' ((map_zsmul _ k z').trans hk)
    rw [homPairing_mapCycles₂, hval] at h
    have hneg : k = -1 := by
      rw [show (A'.comp ((MulAut.congr e) φ : G ≃* G).toMonoidHom).comp e.toMonoidHom =
          A.comp φ.toMonoidHom by ext x; simp [A'],
        show (B'.comp ((MulAut.congr e) φ : G ≃* G).toMonoidHom).comp e.toMonoidHom =
          B.comp φ.toMonoidHom by ext x; simp [B'], h2] at h
      simpa [hz] using h
    rw [hneg, neg_one_zsmul] at hk
    rw [← ConcreteCategory.comp_apply, H2π_comp_map, ConcreteCategory.comp_apply]
    exact hk.symm

/-- Cyclic second homology of a surface group is infinite cyclic. -/
theorem nonempty_iso_secondHomology (hg : 1 ≤ g) (e : PresentedGroup {surfaceRelator g} ≃* G)
    (u : groupHomology (Rep.trivial ℤ G ℤ) 2) (hu : ∀ c, ∃ k : ℤ, k • u = c) :
    Nonempty (groupHomology (Rep.trivial ℤ G ℤ) 2 ≅ ModuleCat.of ℤ ℤ) := by
  obtain ⟨v, hv, -⟩ := exists_generator hg e u hu
  have h : ⇑(LinearMap.toSpanSingleton ℤ (groupHomology (Rep.trivial ℤ G ℤ) 2 : Type) v) =
      fun k : ℤ => k • v := funext fun k => by
    simpa using Int.cast_smul_eq_zsmul ℤ k v
  exact ⟨(LinearEquiv.ofBijective _ (h ▸ hv)).symm.toModuleIso⟩

/-- The outer classes fixing the second homology have index two. -/
theorem index_secondHomologyFixing (hg : 1 ≤ g) (e : PresentedGroup {surfaceRelator g} ≃* G)
    (u : groupHomology (Rep.trivial ℤ G ℤ) 2) (hu : ∀ c, ∃ k : ℤ, k • u = c) :
    (OuterMulAut.secondHomologyFixing G).index = 2 := by
  obtain ⟨v, hv, a, ha⟩ := exists_generator hg e u hu
  have key : ∀ b : MulAut G, ∃ k : ℤ,
      map (b : G ≃* G).toMonoidHom (trivialResHom _) 2 v = k • v :=
    fun b => (hv.2 _).imp fun k hk => hk.symm
  have hmul : ∀ b c : MulAut G, ∀ x, map ((b * c : MulAut G) : G ≃* G).toMonoidHom
      (trivialResHom _) 2 x = map (b : G ≃* G).toMonoidHom (trivialResHom _) 2
        (map (c : G ≃* G).toMonoidHom (trivialResHom _) 2 x) := fun b c x => by
    rw [← ConcreteCategory.comp_apply, ← map_trivialResHom_comp]
    rfl
  have hmem : ∀ b : MulAut G, b ∈ MulAut.secondHomologyFixing G ↔
      map (b : G ≃* G).toMonoidHom (trivialResHom _) 2 v = v := fun b => by
    rw [MulAut.mem_secondHomologyFixing_iff]
    refine ⟨fun h => by rw [h]; rfl, fun h => ModuleCat.hom_ext (LinearMap.ext fun c => ?_)⟩
    obtain ⟨k, rfl⟩ := hv.2 c
    show _ = k • v
    rw [map_zsmul, h]
  have hsign : ∀ b : MulAut G, map (b : G ≃* G).toMonoidHom (trivialResHom _) 2 v = v ∨
      map (b : G ≃* G).toMonoidHom (trivialResHom _) 2 v = -v := fun b => by
    obtain ⟨k, hk⟩ := key b
    obtain ⟨l, hl⟩ := key b⁻¹
    have h : (l * k) • v = (1 : ℤ) • v := by
      have h1 := hmul b b⁻¹ v
      rw [hl, map_zsmul, hk, ← mul_zsmul, mul_inv_cancel] at h1
      rw [one_zsmul, ← h1]
      refine Eq.trans ?_ (ConcreteCategory.id_apply v)
      rw [← map_trivialResHom_id (G := G) 2]
      rfl
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' (hv.1 h) with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl (by simpa using hk)
    · exact .inr (by simpa using hk)
  have hne : v ≠ -v := fun h => by
    have := hv.1 (show (1 : ℤ) • v = (-1 : ℤ) • v by simpa using h)
    omega
  have h2 : (MulAut.secondHomologyFixing G).index = 2 := by
    refine Subgroup.index_eq_two_iff.2 ⟨a, fun b => ?_⟩
    rw [hmem, hmem, hmul, ha, map_neg]
    rcases hsign b with h | h
    · exact .inr ⟨h, fun h' => hne (by rw [h] at h'; exact h'.symm)⟩
    · exact .inl ⟨by rw [h, neg_neg], fun h' => hne (h'.symm.trans h)⟩
  rw [← h2]
  refine Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _) ?_
  rw [QuotientGroup.ker_mk']
  rintro _ ⟨c, rfl⟩
  exact (mapCycles₂_comp_H2π_eq_iff _).2 (map_conj_eq_id c)

end Surface
