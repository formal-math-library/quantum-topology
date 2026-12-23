/-
Stable maps out of a cofibre sequence, and stable maps between spheres of increasing dimension.
-/
import Canon.Lemmas.Topology.CollapseSuspend
import Canon.Lemmas.Topology.FormalSuspensionCategory
import Canon.Lemmas.Topology.SphereMaps

/-!
# Stable maps out of cofibre sequences and spheres

For a cofibre sequence `P → Q → R` of pointed spaces, the stable maps out of the three formal
suspensions `(P, n)`, `(Q, n)`, `(R, n)` form a sequence that is exact in the middle: a stable map
out of `(Q, n)` whose restriction to `(P, n)` is zero extends over `(R, n)`.  For `n < m` there is
only one stable map `(S⁰, n) ⟶ (S⁰, m)`: the stable stems of negative degree vanish.

## Main results

* `PointedTopCat.exists_comp_homotopic_of_cofibre`: the unstable extension property.
* `Topology.FormalSuspension.StableMap.exists_comp_eq_of_comp_eq_constHom`: exactness.
* `Topology.FormalSuspension.subsingleton_hom_bool_of_lt`: negative stems vanish.
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval

namespace PointedTopCat

/-- The iterated reduced suspensions of the two maps of a cofibre sequence form a cofibre
sequence. -/
theorem isCofibreSequence_iteratedSuspension_map {P Q R : PointedTopCat.{u}} {i : P ⟶ Q}
    {c : Q ⟶ R} (h : IsCofibreSequence i.right.hom c.right.hom) (m : ℕ) :
    IsCofibreSequence ((iteratedSuspension m).map i).right.hom
      ((iteratedSuspension m).map c).right.hom := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.suspend

/-- **Extension over the cofibre.**  A pointed map out of the middle space of a cofibre sequence
whose restriction to the first space is null homotopic is homotopic to a map that factors
through the collapse. -/
theorem exists_comp_homotopic_of_cofibre {P Q R Z : PointedTopCat.{u}} {i : P ⟶ Q} {c : Q ⟶ R}
    (h : IsCofibreSequence i.right.hom c.right.hom) (f : Q ⟶ Z)
    (hf : homotopic (i ≫ f) (constHom P Z)) : ∃ g : R ⟶ Z, homotopic f (c ≫ g) := by
  obtain ⟨H, H0, H1, Hb⟩ := ContinuousMap.exists_map_of_homotopicOfPairs hf
  obtain ⟨G, G0, GA, -⟩ := h.cofibred.exists_extension f.right.hom
    ⟨fun z => H (z.2, h.isEmbedding.toHomeomorph.symm z.1), by fun_prop⟩ (fun a => by
      change H (0, h.isEmbedding.toHomeomorph.symm a) = _
      rw [H0]
      exact congrArg f.right.hom (congrArg Subtype.val
        (h.isEmbedding.toHomeomorph.apply_symm_apply a)))
  have hpt : (Q.pt : Q.right) ∈ range i.right.hom := ⟨P.pt, h.map_pt⟩
  have hGpt : ∀ t, G (Q.pt, t) = Z.pt := fun t => by
    have he : h.isEmbedding.toHomeomorph.symm ⟨Q.pt, hpt⟩ = P.pt := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext h.map_pt.symm
    exact (GA ⟨Q.pt, hpt⟩ t).trans (by
      change H (t, _) = _
      rw [he]
      exact Hb t P.pt rfl)
  have hG1 : ∀ a ∈ range i.right.hom, G (a, 1) = Z.pt := fun a ha => by
    exact (GA ⟨a, ha⟩ 1).trans (H1 _)
  obtain ⟨g, hg⟩ := h.isCollapse.exists_lift (⟨fun x => G (x, 1), by fun_prop⟩ : C(Q.right, Z.right))
    fun a ha a' ha' => (hG1 a ha).trans (hG1 a' ha').symm
  refine ⟨Under.homMk (TopCat.ofHom g) (by
    ext ⟨⟩
    change g R.pt = Z.pt
    rw [← h.collapse_pt]
    exact (hg Q.pt).trans (hGpt 1)), ?_⟩
  exact ContinuousMap.homotopicOfPairs_of_map ⟨fun z => G (z.2, z.1), by fun_prop⟩
    (fun x => G0 x) (fun x => (hg x).symm) fun t x hx => by
      rw [mem_singleton_iff] at hx ⊢
      rw [hx]
      exact hGpt t

end PointedTopCat

namespace Topology

namespace FormalSuspension

open PointedTopCat (iteratedSuspension suspension homotopic constHom)

namespace StableMap

/-- A pointed map represents the same stable map as its iterated suspensions. -/
theorem of_iteratedSuspension_map {P Q : PointedTopCat.{u}} (i : P ⟶ Q) (n : ℤ) (p : ℕ) :
    of (E := ⟨P, n⟩) (F := ⟨Q, n⟩) p p rfl ((iteratedSuspension p).map i) =
      of (E := ⟨P, n⟩) (F := ⟨Q, n⟩) 0 0 rfl i := by
  induction p with
  | zero => rfl
  | succ p ih => exact (of_suspension_map (E := ⟨P, n⟩) (F := ⟨Q, n⟩) p p rfl _ rfl).trans ih

/-- **Exactness.**  For a cofibre sequence `P → Q → R`, a stable map `φ` out of `(Q, n)` whose
restriction to `(P, n)` is a zero stable map factors through `(R, n)`. -/
theorem exists_comp_eq_of_comp_eq_constHom {P Q R : PointedTopCat.{u}} {i : P ⟶ Q} {c : Q ⟶ R}
    (h : IsCofibreSequence i.right.hom c.right.hom) {n : ℤ} {F : FormalSuspension.{u}}
    (p q : ℕ) (hd : n - p = F.degree - q)
    (f : (iteratedSuspension p).obj Q ⟶ (iteratedSuspension q).obj F.space)
    (hf : of (E := ⟨P, n⟩) (F := ⟨Q, n⟩) 0 0 rfl i ≫ of (E := ⟨Q, n⟩) p q hd f =
      of (E := ⟨P, n⟩) (F := F) p q hd (constHom _ _)) :
    ∃ ψ : (⟨R, n⟩ : FormalSuspension) ⟶ F,
      of (E := ⟨Q, n⟩) (F := ⟨R, n⟩) 0 0 rfl c ≫ ψ = of (E := ⟨Q, n⟩) p q hd f := by
  rw [← of_iteratedSuspension_map i n p, of_comp_of, of_eq_of_iff] at hf
  obtain ⟨j, hj⟩ := hf
  rw [CategoryTheory.Functor.map_comp, PointedTopCat.iteratedSuspension_map_constHom] at hj
  have hs := PointedTopCat.isCofibreSequence_iteratedSuspension_map
    (PointedTopCat.isCofibreSequence_iteratedSuspension_map h p) j
  obtain ⟨g, hg⟩ := PointedTopCat.exists_comp_homotopic_of_cofibre hs
    ((iteratedSuspension j).map f) hj
  refine ⟨of (p + j) (q + j) (by change n - _ = _; push_cast; omega)
    (eqToHom (PointedTopCat.iteratedSuspension_add_obj R p j) ≫ g ≫
      eqToHom (PointedTopCat.iteratedSuspension_add_obj F.space q j).symm), ?_⟩
  have hf' : of (E := ⟨Q, n⟩) p q hd f = of (E := ⟨Q, n⟩) (F := F) (p + j) (q + j)
      (by change n - _ = _; push_cast; omega)
      (eqToHom (PointedTopCat.iteratedSuspension_add_obj Q p j) ≫ (iteratedSuspension j).map f ≫
        eqToHom (PointedTopCat.iteratedSuspension_add_obj F.space q j).symm) :=
    (mk_iterate_susp _ j).symm.trans (congrArg (Quot.mk _) (Rep.iterate_susp_mk (E := ⟨Q, n⟩) (F := F) p q hd f j))
  rw [hf', ← of_iteratedSuspension_map c n (p + j), of_comp_of]
  have hc : (iteratedSuspension (p + j)).map c =
      eqToHom (PointedTopCat.iteratedSuspension_add_obj Q p j) ≫
        (iteratedSuspension j).map ((iteratedSuspension p).map c) ≫
          eqToHom (PointedTopCat.iteratedSuspension_add_obj R p j).symm := by
    clear hs hj hg hf' g
    induction j with
    | zero => simp; rfl
    | succ j ih =>
      change suspension.map ((iteratedSuspension (p + j)).map c) = _
      rw [ih, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map,
        eqToHom_map]
      rfl
  refine of_eq_of_homotopic _ _ _ ?_
  rw [hc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc ((iteratedSuspension j).map ((iteratedSuspension p).map c))]
  exact (PointedTopCat.homotopic_eqToHom_comp_comp_eqToHom_iff _ _ _ _).2
    (PointedTopCat.congruence_homotopic.equivalence.symm hg)

/-- The composite of the two maps of a cofibre sequence is the zero stable map. -/
theorem of_comp_of_cofibre {P Q R : PointedTopCat.{u}} {i : P ⟶ Q} {c : Q ⟶ R}
    (h : IsCofibreSequence i.right.hom c.right.hom) (n : ℤ) :
    of (E := ⟨P, n⟩) (F := ⟨Q, n⟩) 0 0 rfl i ≫ of (E := ⟨Q, n⟩) (F := ⟨R, n⟩) 0 0 rfl c =
      of (E := ⟨P, n⟩) (F := ⟨R, n⟩) 0 0 rfl (constHom _ _) := by
  refine (of_comp_of (E := ⟨P, n⟩) (F := ⟨Q, n⟩) (G := ⟨R, n⟩) 0 0 0 rfl rfl i c).trans
    (congrArg (of (E := ⟨P, n⟩) (F := ⟨R, n⟩) 0 0 rfl) ?_)
  ext x
  change c.right.hom (i.right.hom x) = R.pt
  exact (h.isCollapse.eq_of_mem (mem_range_self x) ⟨P.pt, h.map_pt⟩).trans h.collapse_pt

end StableMap

/-- **The stable stems of negative degree vanish.**  For `n < m` there is exactly one stable map
`(S⁰, n) ⟶ (S⁰, m)`. -/
theorem subsingleton_hom_bool_of_lt {n m : ℤ} (h : n < m) :
    Subsingleton ((⟨PointedTopCat.of Bool true, n⟩ : FormalSuspension.{0}) ⟶
      ⟨PointedTopCat.of Bool true, m⟩) := by
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨N, hN⟩ := StableMap.exists_of_eq_of_le φ
  obtain ⟨M, hM⟩ := StableMap.exists_of_eq_of_le ψ
  obtain ⟨p, q, hd, hNp, hMp, hp, hpq⟩ : ∃ p q : ℕ,
      n - p = m - q ∧ N ≤ p ∧ M ≤ p ∧ 0 < p ∧ p < q :=
    ⟨N + M + 1, N + M + 1 + (m - n).toNat, by push_cast; omega, by omega, by omega, by omega,
      by omega⟩
  obtain ⟨f, rfl⟩ := hN p q hd hNp
  obtain ⟨g, rfl⟩ := hM p q hd hMp
  exact StableMap.of_eq_of_homotopic p q hd
    (PointedTopCat.homotopic_of_lt_iteratedSuspension hp hpq f g)

end FormalSuspension

end Topology
