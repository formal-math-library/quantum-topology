import Canon.Lemmas.Supergeometry.Join
import Canon.Lemmas.Supergeometry.Line.Dimension

/-!
# Families of super Euclidean lines glued from two open pieces

## Main results

* `Supermanifold.LineFamily.exists_isUnion`: two families with isomorphic open subsets are glued.
* `Supermanifold.LineFamily.existsUnique_isometry`: isometries on the two parts that agree on the
  intersection come from exactly one isometry.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace Supermanifold.LineFamily

variable {S : Supermanifold.{0}}

/-- Coordinates that are isometric after an injective isometry are isometric. -/
theorem Isometry.isometricAt_of_pullback {A : LineFamily S} {M : Supermanifold.{0}} {p : Hom M S}
    {a : Hom A.total M} (hp : p.comp a = A.proj) (ha : a.IsOpenEmbeddingOn ⊤) {c c' : LineChart M}
    {x : A.total.space} (h : (c.pullback a).IsometricAt A.proj (c'.pullback a) x) :
    c.IsometricAt p c' (a x) :=
  h.descend (r := .id S) hp ha (isOpenEmbeddingOn_id ⊤) trivial trivial

/-- The chart `c` is isometric to the charts of the open subset `A`. -/
def IsCompatible (A : LineFamily S) {M : Supermanifold.{0}} (a : Hom A.total M) (c : LineChart M) :
    Prop :=
  ∀ e ∈ A.atlas, ∀ x ∈ e.domain, a x ∈ c.domain → e.IsometricAt A.proj (c.pullback a) x

section

variable {W A B : LineFamily S} {i : Isometry (.id S) W A} {j : Isometry (.id S) W B}
  {M : Supermanifold.{0}} {a : Hom A.total M} {b : Hom B.total M} {p : Hom M S}

/-- A chart of one part is a chart of the whole. -/
theorem exists_isCompatible (h : IsUnion a b i.map j.map) (hj : Function.Injective j.map)
    (hpa : p.comp a = A.proj) (x : A.total.space) : ∃ c : LineChart M, a x ∈ c.domain ∧
      c.IsOpenEmbedding p ∧ A.IsCompatible a c ∧ B.IsCompatible b c := by
  obtain ⟨e, he, hx⟩ := A.exists_chart x
  obtain ⟨c, hc, hd, hce⟩ := (A.isOpenEmbedding e he).exists_descend (r := .id S) hpa
    (h.left.mono (le_top : e.domain ≤ ⊤)) (isOpenEmbeddingOn_id ⊤) (fun _ _ => trivial) le_rfl
  have hmem {x} (hx : a x ∈ c.domain) : x ∈ e.domain := by
    obtain ⟨x', hx', e'⟩ := hd.subset hx
    exact h.left.isOpenEmbedding.injective e' ▸ hx'
  refine ⟨c, hd.superset ⟨x, hx, rfl⟩, hc, fun e' he' x' hx' hx'' =>
    (A.isometricAt e' he' e he x' hx' (hmem hx'')).trans (hce x' (hmem hx'')),
    fun d hd' y hy hy' => ?_⟩
  obtain ⟨x', hx', e'⟩ := hd.subset hy'
  obtain ⟨w, rfl, rfl⟩ := h.apply_eq_iff.1 e'
  obtain ⟨k, hk, hw⟩ := W.exists_chart w
  refine Isometry.isometricAt_of_pullback j.proj_comp (j.isOpenEmbeddingOn hj) ?_
  have h₁ := (i.isometricAt k hk e he w hw hx').trans ((hce _ hx').map (f := .id S) i.proj_comp)
  exact (j.isometricAt k hk d hd' w hw hy).symm.trans
    ((congrArg (fun f => k.IsometricAt W.proj (c.pullback f) w) h.comm).mp h₁)

end

/-- Two families with isomorphic open subsets are glued to a family in which they intersect in this
subset, if its points form a closed subset of the product. -/
theorem exists_isUnion {W A B : LineFamily S} (i : Isometry (.id S) W A)
    (j : Isometry (.id S) W B) (hi : Function.Injective i.map) (hj : Function.Injective j.map)
    (h : IsClosed (range fun w => (i.map w, j.map w))) :
    ∃ (M : LineFamily S) (a : Isometry (.id S) A M) (b : Isometry (.id S) B M),
      IsUnion a.map b.map i.map j.map := by
  obtain ⟨M, a, b, hM⟩ := Supermanifold.exists_isUnion (i.isOpenEmbeddingOn hi)
    (j.isOpenEmbeddingOn hj) h A.exists_isOpenEmbeddingOn B.exists_isOpenEmbeddingOn
  obtain ⟨p, ⟨hpa, hpb⟩, -⟩ := hM.existsUnique_hom (f := A.proj) (g := B.proj)
    (i.proj_comp.trans j.proj_comp.symm)
  let F : LineFamily S :=
    { total := M
      proj := p
      atlas := {c | c.IsOpenEmbedding p ∧ A.IsCompatible a c ∧ B.IsCompatible b c}
      isOpenEmbedding := fun _ hc => hc.1
      exists_chart := fun y => by
        rcases hM.cover.ge (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · obtain ⟨c, hc, h⟩ := exists_isCompatible hM hj hpa x
          exact ⟨c, h, hc⟩
        · obtain ⟨c, hc, h, hb, ha⟩ :=
            exists_isCompatible (hM.symm (j.isOpenEmbeddingOn hj)) hi hpb x
          exact ⟨c, ⟨h, ha, hb⟩, hc⟩
      isometricAt := fun c hc d hd y hy hy' => by
        rcases hM.cover.ge (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · obtain ⟨e, he, hx⟩ := A.exists_chart x
          exact Isometry.isometricAt_of_pullback hpa hM.left
            ((hc.2.1 e he x hx hy).symm.trans (hd.2.1 e he x hx hy'))
        · obtain ⟨e, he, hx⟩ := B.exists_chart x
          exact Isometry.isometricAt_of_pullback hpb hM.right
            ((hc.2.2 e he x hx hy).symm.trans (hd.2.2 e he x hx hy')) }
  exact ⟨F, ⟨a, hpa, fun e he c hc x hx hx' => hc.2.1 e he x hx hx'⟩,
    ⟨b, hpb, fun e he c hc x hx hx' => hc.2.2 e he x hx hx'⟩, hM⟩

variable {S' : Supermanifold.{0}} {r : Hom S S'} {N : LineFamily S'}

/-- A morphism is isometric at the points of an open subset if its restriction is an isometry. -/
theorem Isometry.isometricAt_of_comp {P M : LineFamily S} (p : Isometry (.id S) P M)
    (q : Isometry r P N) (hp : p.map.IsOpenEmbeddingOn ⊤) {s : Hom M.total N.total}
    (hq : s.comp p.map = q.map) {c : LineChart M.total} (hc : c ∈ M.atlas) {d : LineChart N.total}
    (hd : d ∈ N.atlas) {x : P.total.space} (hx : p.map x ∈ c.domain)
    (hx' : s (p.map x) ∈ d.domain) : c.IsometricAt M.proj (d.pullback s) (p.map x) := by
  obtain ⟨e, he, hxe⟩ := P.exists_chart x
  refine isometricAt_of_pullback p.proj_comp hp ((p.isometricAt e he c hc x hxe hx).symm.trans ?_)
  exact (congrArg (fun k => e.IsometricAt P.proj (d.pullback k) x) hq).mpr
    (q.isometricAt e he d hd x hxe (hq ▸ hx'))

/-- A family that is covered by two open subsets is their pushout. -/
theorem existsUnique_isometry {W A B M : LineFamily S} {i : Isometry (.id S) W A}
    {j : Isometry (.id S) W B} {a : Isometry (.id S) A M} {b : Isometry (.id S) B M}
    (h : IsUnion a.map b.map i.map j.map) (f : Isometry r A N) (g : Isometry r B N)
    (hfg : f.map.comp i.map = g.map.comp j.map) :
    ∃! s : Isometry r M N, s.map.comp a.map = f.map ∧ s.map.comp b.map = g.map := by
  obtain ⟨s, ⟨hsa, hsb⟩, hs⟩ := h.existsUnique_hom hfg
  refine ⟨⟨s, ?_, fun c hc d hd y hy hy' => ?_⟩, ⟨hsa, hsb⟩, fun ⟨t, _, _⟩ ht => by
    obtain rfl := hs t ht
    rfl⟩
  · refine (h.existsUnique_hom (f := r.comp A.proj) (g := r.comp B.proj)
      (congrArg r.comp (i.proj_comp.trans j.proj_comp.symm))).unique ⟨?_, ?_⟩
        ⟨congrArg r.comp a.proj_comp, congrArg r.comp b.proj_comp⟩
    · exact (congrArg N.proj.comp hsa).trans f.proj_comp
    · exact (congrArg N.proj.comp hsb).trans g.proj_comp
  · rcases h.cover.ge (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact a.isometricAt_of_comp f h.left hsa hc hd hy hy'
    · exact b.isometricAt_of_comp g h.right hsb hc hd hy hy'

end Supermanifold.LineFamily

end
