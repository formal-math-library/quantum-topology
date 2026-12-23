/-
A homeomorphism of a cover glued from ideal triangles that keeps the cusps is brought to one
that keeps every side, by the lift of a homeomorphism of the base isotopic to the identity.
-/
import Canon.Lemmas.QuantumTrace.Isotopy.BoundaryCuspNormal
import Canon.Lemmas.Surface.IdealRealization.StraightenAll

/-!
# A homeomorphism of the cover that keeps the cusps keeps the sides, up to isotopy

Let the triangles of a glued space `X` be the translates `(g, f)` of finitely many triangles by
the elements of a group `G`, forming a tree, let `G` act on `X` by translation of the triangles
and on the names of the vertices, the cusps, and let `p : X → S` be a quotient covering map for
this action.  Let a side be determined by the pair of the cusps at its ends, and let the
corners at every cusp form one fan.  Then every homeomorphism `Φ` of `X` that commutes with
the group and keeps the neighbourhoods of every cusp becomes, after composition with a
homeomorphism `Ψ` of `X` that commutes with the group and covers a homeomorphism of `S`
isotopic to the identity, a map that carries every side of every triangle onto itself.

The proof assembles the normalisation of `Φ` near the cusps, one orbit of cusps at a time
(`Surface.IdealRealization.exists_homeomorph_forall_cusp`, with the normalisation at a cusp
`Surface.IdealRealization.exists_homeomorph_of_cusp`), and the straightening of the images of
all sides (`Surface.IdealRealization.exists_homeomorph_straighten_all`).

## Main statement

* `Surface.IdealRealization.exists_homeomorph_image_sideSet`: the statement above.
-/

open Set Topology Filter

namespace Surface

namespace IdealRealization

variable {G F₀ E C : Type*} [Group G] {side' : G × F₀ → Fin 3 → E}
  {vert : G × F₀ → Fin 3 → C} [MulAction G (IdealRealization side')] [MulAction G C]
  {S : Type*} [TopologicalSpace S] {p : IdealRealization side' → S}

/-- **A homeomorphism of the cover that keeps the cusps keeps the sides, up to isotopy.**  Let
the triangles of a tree be the translates of finitely many triangles by the elements of a
group which acts on the glued space by translation of the triangles, with quotient covering
map `p` onto a Hausdorff space, and permutes the names of the vertices accordingly; let two
translates of a side have different labels, let every side be determined by the pair of the
cusps at its ends, and let the corners at every cusp form one fan.  For every homeomorphism
`Φ` of the glued space that commutes with the group and keeps the neighbourhoods of every cusp
there are a homeomorphism `Ψ` of the glued space commuting with the group and the
homeomorphism `ψ` of the quotient that it covers such that `ψ` is isotopic to the identity and
`Ψ ∘ Φ` maps every side of every triangle onto itself. -/
theorem exists_homeomorph_image_sideSet [Finite F₀] [T2Space S] (htree : IsTreeLabelling side')
    (hV : IsVertexLabelling side' vert)
    (hmk : ∀ (g : G) (p : G × F₀) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hmul : ∀ (g : G) (p q : G × F₀) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l)
    (hvert : ∀ (g : G) (p : G × F₀) (j : Fin 3), vert (g * p.1, p.2) j = g • vert p j)
    (hinj : ∀ (g h : G) (f : F₀) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hpair : ∀ (c c' : G × F₀) (m m' : Fin 3),
      s(vert c m, vert c (m + 1)) = s(vert c' m', vert c' (m' + 1)) → side' c m = side' c' m')
    (hfan : ∀ (v : C) (p q : (G × F₀) × Fin 3), vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side') p q)
    (hp : IsQuotientCoveringMap p G)
    (Φ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΦG : ∀ (g : G) (x : IdealRealization side'), Φ (g • x) = g • Φ x)
    (hΦ : ∀ u : C, Tendsto Φ (hV.cusp u) (hV.cusp u)) :
    ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S),
      (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      ∀ (c : G × F₀) (m : Fin 3), Ψ '' (Φ '' sideSet side' c m) = sideSet side' c m := by
  obtain ⟨Ψ₁, ψ₁, hΨ₁G, hψ₁, hiso₁, -, r, hr, hnorm⟩ :=
    exists_homeomorph_forall_cusp (p := p) hV hmk hvert
      (exists_homeomorph_of_cusp htree hV hmk hmul hvert hpair hfan hp) Φ hΦG hΦ
  obtain ⟨Ψ₂, ψ₂, hΨ₂G, hψ₂, hiso₂, -, hsides⟩ :=
    exists_homeomorph_straighten_all hp htree hinj hmk (Φ.trans Ψ₁)
      (fun g x => by
        change Ψ₁ (Φ (g • x)) = g • Ψ₁ (Φ x)
        rw [hΦG, hΨ₁G]) ⟨r, hr, hnorm⟩
  refine ⟨Ψ₁.trans Ψ₂, ψ₁.trans ψ₂, fun g x => ?_, fun x => ?_, hiso₁.refl_trans hiso₂,
    fun c m => ?_⟩
  · change Ψ₂ (Ψ₁ (g • x)) = g • Ψ₂ (Ψ₁ x)
    rw [hΨ₁G, hΨ₂G]
  · change ψ₂ (ψ₁ (p x)) = p (Ψ₂ (Ψ₁ x))
    rw [hψ₁, hψ₂]
  · refine Eq.trans ?_ (hsides c m)
    rw [image_image, image_image]
    rfl

end IdealRealization

end Surface
