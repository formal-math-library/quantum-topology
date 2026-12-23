/-
The star of a common face of two tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Starring

/-!
# Starring a common face

Two tetrahedra with a common face are exchanged for the six cones from a new vertex of that face,
with the ports of the bipyramid, by a 1–4 and a 2–3 move.

This file is a lemma library.
-/

open Equiv Finset

namespace TetrahedralGluing

namespace Patch

/-- The six tetrahedra around the new vertex of a common face: the tetrahedron `(i, k)` is the
cone over the face `k` of the tetrahedron `i`, with the label `k` for the new vertex. -/
def faceStar : Patch (Fin 2 × Fin 3) (Fin 2 × Fin 3) where
  partner
    | .inl ((i, k), c) => if c = k.castSucc then .inr (i, k)
        else if h : c = 3 then .inl ((1 - i, k), 3)
        else .inl ((i, c.castLT (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ c.isLt)
          fun e => h (Fin.ext e))), k.castSucc)
    | .inr (i, k) => .inl ((i, k), k.castSucc)
  map
    | .inl ((_, k), c) => if c = k.castSucc then swap c 3 else if c = 3 then 1
        else swap k.castSucc c
    | .inr (_, k) => swap k.castSucc 3
  partner_partner := by decide +kernel
  partner_ne := by decide +kernel
  map_self := by decide +kernel
  map_partner := by decide +kernel
  isLeft_port _ := rfl

/-- The names of two tetrahedra with a common face among six. -/
def twoName (i : Fin 2) (c : Fin 4) : Fin 6 :=
  (twoVertex (i, c)).castSucc

/-- The names in the star of the common face, the new vertex the last. -/
def starName (x : Fin 2 × Fin 3) (c : Fin 4) : Fin 6 :=
  if c = x.2.castSucc then 5 else twoName x.1 c

/-- The names of the ports of the bipyramid. -/
def sixPort (b : Fin 2 × Fin 3) (c : Fin 4) : Fin 6 :=
  twoName b.1 (swap b.2.castSucc 3 c)

/-- The bipyramid is exchanged for the star of its common face by moves keeping the marks of the
five old vertices. -/
theorem markedEquivalent_faceStar (μ : Fin 6 → Prop) (hμ : ¬μ 5) :
    twoBipyramid.MarkedEquivalent (fun c => μ (twoName c.1 c.2)) faceStar
      fun c => μ (starName c.1 c.2) := by
  let F : Finset (Finset (Fin 6)) := univ.image fun i => univ.image (twoName i)
  have hdeg : ∀ t ∈ (univ : Finset (Fin 6)).powersetCard 3,
      triangleDegree F sixPort t = 0 ∨ triangleDegree F sixPort t = 2 := by
    decide +kernel
  have hF : IsRegion F sixPort :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      fun t ht => hdeg t (by simp [mem_powersetCard, ht])⟩
  have hP : twoBipyramid.Realises twoName F sixPort :=
    ⟨hF, ⟨hF.isNamed (by decide +kernel) (by decide +kernel) fun s => by simp [F],
      by decide +kernel⟩, fun s => by simp [F]⟩
  have hstep : RegionEquivalent sixPort μ F (starFacets F {0, 1, 2} 5) :=
    RegionEquivalent.starTriangle hF rfl (by decide +kernel) (by decide +kernel) hμ
  have heq : starFacets F {0, 1, 2} 5 = univ.image fun x => univ.image (starName x) := by
    decide +kernel
  have hF' : IsRegion (univ.image fun x => univ.image (starName x)) sixPort :=
    heq ▸ (RegionEquivalent.isRegion_iff hstep).1 hF
  have hQ : faceStar.Realises starName (starFacets F {0, 1, 2} 5) sixPort := by
    rw [heq]
    exact ⟨hF', ⟨hF'.isNamed (by decide +kernel) (by decide +kernel) fun s => by simp,
      by decide +kernel⟩, fun s => by simp⟩
  exact hstep.markedEquivalent hP hQ

end Patch

end TetrahedralGluing
