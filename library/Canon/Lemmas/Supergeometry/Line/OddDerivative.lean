import Canon.Lemmas.Supergeometry.Line.LocalModel

/-!
# The derivative in the direction of the odd coordinate

## Main results

* `Supermanifold.LineChart.IsOpenEmbedding.exists_oddDerivative`: the derivative at a point of a
  chart.
* `Supermanifold.LineFamily.eq_of_id_eq_mk`: near a point no two multiples of the odd coordinate
  differ by a function of the parameters.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

namespace LineChart

variable {M S : Supermanifold.{0}} {p : Hom M S} {c : LineChart M} {y : M.space}

/-- The derivative in the direction of the odd coordinate at a point of a chart. -/
theorem IsOpenEmbedding.exists_oddDerivative (hc : c.IsOpenEmbedding p) (hy : y ∈ c.domain) :
    ∃ D : ∀ X : Opens M.space, y ∈ X → M.functions X →ₗ[ℝ] ℝ,
      (∀ X X' (h : X ≤ X') (hX : y ∈ X) a, D X hX (M.restrict h a) = D X' (h hX) a) ∧
      (∀ V X (hV : X ≤ Opens.comap p.toContinuousMap V) (hX : y ∈ X) (b : S.functions V) a,
        D X hX (p.pullTo hV b * a) = S.evalAt ⟨p y, hV hX⟩ b * D X hX a) ∧
      (∀ V X (hV : X ≤ Opens.comap p.toContinuousMap V) (hX : y ∈ X) (b : S.functions V),
        D X hX (p.pullTo hV b) = 0) ∧ D c.domain hy c.coords.odd = 1 := by
  obtain ⟨g, hg, hgy, hgp, hgo⟩ := hc.exists_oddLine hy
  let t : openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) :=
    ⟨0, ⟨0, trivial⟩, trivial, rfl⟩
  let l : (superDomain 0 1 ⊤).functions ⊤ →ₗ[ℝ] ℝ := (LinearMap.proj 0 ∘ₗ ExteriorAlgebra.ιInv) ∘ₗ
    (LinearMap.proj t) ∘ₗ (Subalgebra.val _).toLinearMap
  have hl (r : ℝ) : l (algebraMap ℝ _ r) = 0 := by
    refine (congrArg (fun x : Fin 1 → ℝ => x 0) ?_ : _ = (0 : Fin 1 → ℝ) 0)
    change ExteriorAlgebra.ιInv (algebraMap ℝ _ r) = 0
    simp [ExteriorAlgebra.ιInv, TrivSqZeroExt.algebraMap_eq_inl]
  have hX {X : Opens M.space} (h : y ∈ X) (t) : g t ∈ X := (hgy t).symm ▸ h
  let γ {X : Opens M.space} (h : y ∈ X) : SuperCommAlgebra.Hom (M.functions X) _ :=
    g.pullTo (W := ⊤) fun t _ => hX h t
  have hγp {V : Opens S.space} {X : Opens M.space} (hV : X ≤ Opens.comap p.toContinuousMap V)
      (h : y ∈ X) (b : S.functions V) : γ h (p.pullTo hV b) =
        algebraMap ℝ _ (S.evalAt ⟨p y, hV h⟩ b) := by
    refine (congrArg (fun k : SuperCommAlgebra.Hom _ _ => k b) ((p.pullTo_comp_pullTo g (W' := ⊤)
      hV fun t _ => hX h t).trans (Hom.pullTo_congr hgp _ fun _ _ => hV h))).trans ?_
    exact Hom.pullTo_const (x := p y) (V := V) (hV h) _ b
  refine ⟨fun X h => l ∘ₗ (γ h).toAlgHom.toLinearMap, fun X X' h h' a => ?_, fun V X hV h b a => ?_,
    fun V X hV h b => ?_, ?_⟩
  · exact congrArg (fun k : SuperCommAlgebra.Hom _ _ => l (k a))
      (g.pullTo_comp_restrict (W := ⊤) (fun t _ => hX h' t) h)
  · refine (congrArg l ((map_mul (γ h).toAlgHom _ _).trans
      (congrArg (· * γ h a) (hγp hV h b)))).trans ?_
    exact (congrArg l (Algebra.smul_def _ _).symm).trans (map_smul l _ _)
  · exact (congrArg l (hγp hV h b)).trans (hl _)
  · refine (congrArg l hgo).trans ?_
    exact (congrFun (ExteriorAlgebra.ι_leftInverse (R := ℝ) (Pi.single (0 : Fin 1) 1)) 0).trans
      (Pi.single_eq_same _ _)

/-- Near a point of a chart no two multiples of the odd coordinate differ by a function of the
parameters. -/
theorem IsOpenEmbedding.eq_of_zsmul_odd (hc : c.IsOpenEmbedding p) {V : Opens S.space}
    {b : S.functions V} {W : Opens M.space} (h : W ≤ c.domain)
    (hV : W ≤ Opens.comap p.toContinuousMap V) (hy : y ∈ W) {r r' : ℤ}
    (e : r • M.restrict h c.coords.odd =
      r' • M.restrict h c.coords.odd + M.restrict hV (p.pullback V b)) : r = r' := by
  obtain ⟨D, hD, -, hDb, hDc⟩ := hc.exists_oddDerivative (h hy)
  have k := congrArg (D W hy) e
  have k₂ : D W hy (M.restrict hV (p.pullback V b)) = 0 := hDb V W hV hy b
  rw [map_add, map_zsmul, map_zsmul, hD, hDc, k₂, add_zero, zsmul_eq_mul, zsmul_eq_mul, mul_one,
    mul_one] at k
  exact Int.cast_injective k

end LineChart

/-- A morphism that is the identity near `A` keeps the sign of the odd coordinate. -/
theorem LineFamily.eq_of_id_eq_mk {S : Supermanifold.{0}} {Y : LineFamily S}
    {A : Set Y.total.space} {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {κ : {κ : LocalHom Y.total Y.total // A ⊆ κ.domain ∧ κ.image A ⊆ A}}
    (hκ : Germ.id A = Quot.mk _ κ) {y : κ.1.domain} (hy : y.1 ∈ A) {V : Opens S.space}
    {b : S.functions V} {W : Opens (Y.total.sub κ.1.domain).space}
    (h : W ≤ (c.pullback κ.1.map).domain) (h' : W ≤ (c.pullback (Y.total.incl κ.1.domain)).domain)
    (hV : W ≤ Opens.comap (Y.proj.comp (Y.total.incl κ.1.domain)).toContinuousMap V) (hyW : y ∈ W)
    {r r' : ℤ} (e : r • (Y.total.sub κ.1.domain).restrict h (c.pullback κ.1.map).coords.odd =
      r' • (Y.total.sub κ.1.domain).restrict h' (c.pullback (Y.total.incl κ.1.domain)).coords.odd +
        (Y.total.sub κ.1.domain).restrict hV
          ((Y.proj.comp (Y.total.incl κ.1.domain)).pullback V b)) : r = r' := by
  obtain ⟨U, hU, hU', hA, e₁⟩ := Germ.mk_eq_mk_iff.1 hκ
  let j := Y.total.inclusion hU'
  let W' := Opens.comap j.toContinuousMap W
  have hk {X : Opens (Y.total.sub κ.1.domain).space} (h : W ≤ X)
      (a : (Y.total.sub κ.1.domain).functions X) : j.pullTo (W := W') le_rfl
        ((Y.total.sub κ.1.domain).restrict h a) = (Y.total.sub U).restrict
          (fun _ hx => h hx : W' ≤ Opens.comap j.toContinuousMap X) (j.pullback X a) :=
    congrArg (fun k : SuperCommAlgebra.Hom _ _ => k a) (j.pullTo_comp_restrict le_rfl h)
  have e := congrArg (j.pullTo (W := W') le_rfl) e
  rw [map_zsmul, map_add, map_zsmul, hk, hk, hk] at e
  have key {f g : Hom (Y.total.sub U) Y.total} (hf : f = Y.total.incl U) (hg : g = Y.total.incl U)
      (h : W' ≤ (c.pullback f).domain) (h' : W' ≤ (c.pullback g).domain)
      (hV : W' ≤ Opens.comap (Y.proj.comp g).toContinuousMap V)
      (e : r • (Y.total.sub U).restrict h (c.pullback f).coords.odd =
        r' • (Y.total.sub U).restrict h' (c.pullback g).coords.odd +
          (Y.total.sub U).restrict hV ((Y.proj.comp g).pullback V b)) : r = r' := by
    subst hf hg
    exact ((Y.isOpenEmbedding c hc).sub U).eq_of_zsmul_odd h hV (y := (⟨y.1, hA hy⟩ : U)) hyW e
  exact key (e₁.symm.trans (incl_comp_inclusion hU)) (incl_comp_inclusion hU') _ _ _ e

end Supermanifold

end
