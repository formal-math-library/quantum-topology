import Canon.Lemmas.Supergeometry.Line.IntervalMaps
import Canon.Lemmas.Supergeometry.Line.Transition

/-!
# Maps of the point `t = 0` of the line

## Main results

* `Supermanifold.existsUnique_germ_eq_move`: over a superdomain the maps of the point `t = 0` of the
  line to itself are given by isometries of the line that depend on the parameters.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

open SuperCommAlgebra (LineIsometry)
open LineFamily (productCoords)

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}

/-- Near the points of time zero an isometry of the line over a superdomain is given by an isometry
that depends on the parameters. -/
theorem exists_agreeNear_move {κ : LocalHom (line q W).total (line q W).total}
    (h : LineFamily.IsIsometry (.id _) (line q W).toLineFamily (line q W).toLineFamily κ)
    (hκ : range (line q W).incl ⊆ κ.domain) :
    ∃ g, κ.AgreeNear (range (line q W).incl) (.ofHom (move g)) := by
  let S := superDomain p q W
  let Y := line q W
  let c := domainChart q (overOpens W)
  let i := Y.total.incl κ.domain
  have hc : (c.pullback i).IsOpenEmbedding (Y.proj.comp i) :=
    (isOpenEmbedding_domainChart fun _ h => h).sub κ.domain
  let z (s : S.space) : κ.domain := ⟨Y.incl s, hκ ⟨s, rfl⟩⟩
  have hz : Continuous z := Y.incl.toContinuousMap.continuous.subtype_mk _
  have hp (s : S.space) : (Y.proj.comp i) (z s) = s :=
    proj_zeroIncl (fun _ h => h) (mem_overOpens 0) s
  choose V g hg using fun s => h.2 c rfl c rfl (z s) trivial trivial
  let A (s : S.space) : Opens S.space := V s ⊓ ⟨_, (LineChart.isOpen_sendsAt (Y.proj.comp i)
    (c.pullback i) (c.pullback κ.map) (g s)).preimage hz⟩
  have hA (s : S.space) : s ∈ A s := by
    obtain ⟨X, -, -, hV, hX, -⟩ := hg s
    exact ⟨(congrArg (· ∈ V s) (hp s)).mp (hV hX), hg s⟩
  have hAV (s : S.space) : A s ≤ V s := inf_le_left
  obtain ⟨G, hG⟩ := exists_lineIsometry_glue (U := ⊤) (V := A) (fun _ => le_top)
    (fun s _ => ⟨s, hA s⟩) (fun s => (g s).map (S.restrict (hAV s))) fun s s' x hx => by
      obtain ⟨X, k, k', hX, e⟩ := LineChart.SendsAt.unique hc hx.1.2 hx.2.2
      refine ⟨X ⊓ (A s ⊓ A s'), inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right,
        ⟨(congrArg (· ∈ X) (hp x)).mp hX, hx⟩, ?_⟩
      rw [lineIsometry_restrict_restrict, lineIsometry_restrict_restrict,
        ← lineIsometry_restrict_restrict inf_le_left k, e, lineIsometry_restrict_restrict]
  refine ⟨G, LocalHom.agreeNear_of_agreeAt (U := κ.domain) le_rfl le_top hκ ?_⟩
  rintro ⟨_, hx⟩ ⟨s, rfl⟩
  have e₁ : Y.total.inclusion (le_refl κ.domain) = .id _ :=
    incl_comp_injective (incl_comp_inclusion _)
  have e₂ : (LocalHom.ofHom (move G)).map.comp (Y.total.inclusion (le_top : κ.domain ≤ _)) =
      (move G).comp i := (Hom.comp_assoc _ _ _).trans
        (congrArg (move G).comp (incl_comp_inclusion (le_top : κ.domain ≤ _)))
  refine (congrArg₂ (fun f f' : Hom (Y.total.sub κ.domain) Y.total => f.AgreeAt f' (z s))
    (congrArg κ.map.comp e₁) e₂).mpr ?_
  have h₁ := LineChart.SendsAt.congr (hg s) (hAV s) le_top ((congrArg (· ∈ A s) (hp s)).mpr (hA s))
    (hG s).symm
  have hm : Y.proj.comp (move G) = Y.proj :=
    (productCoords q W).proj_comp_move (productCoords q W) (.id _) G
  refine LineChart.SendsAt.agreeAt (r := Y.proj) (f := κ.map) (f' := (move G).comp i)
    (isOpenEmbedding_domainChart fun _ h => h) (h.1.trans ?_) h₁
    ⟨⊤, le_rfl, fun _ _ => trivial, fun _ _ => trivial, trivial, ?_⟩
  · exact (congrArg (Hom.comp · i) hm).symm
  · exact coords_move_comp G i

/-- Over a superdomain the maps of the point `t = 0` of the line to itself are given by isometries of
the line that depend on the parameters. -/
theorem existsUnique_germ_eq_move (φ : LineObject.Map (.id _) (line q W) (line q W)) :
    ∃! g : LineIsometry ((superDomain p q W).functions ⊤),
      ∃ h, φ.germ = Quot.mk _ ⟨.ofHom (move g), h⟩ := by
  obtain ⟨κ, e, hκ, -⟩ := φ.exists_isMap
  obtain ⟨g, hg⟩ := exists_agreeNear_move hκ κ.2.1
  refine ⟨g, ⟨⟨fun _ _ => trivial, hg.symm.image_subset.trans κ.2.2⟩, e.trans (Quot.sound hg)⟩,
    fun g' ⟨h', e'⟩ => eq_of_agreeAt fun s => (exists_zero (q := q) s).imp fun x hx => ⟨hx.2,
      agreeAt_of_agreeNear ((Germ.mk_eq_mk_iff.1 (e'.symm.trans e)).trans hg) hx.1⟩⟩

/-- Over a point, the point `t = 0` of the line has two automorphisms. -/
theorem card_map_line : Nat.card (LineObject.Map (.id _) (line 0 (⊤ : Opens (EuclideanSpace ℝ
    (Fin 0)))) (line 0 ⊤)) = 2 := by
  let S := superDomain 0 0 (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))
  let x : (⊤ : Opens S.space) := ⟨(⟨0, trivial⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))), trivial⟩
  have hS : Subsingleton S.space :=
    inferInstanceAs (Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  let k (ε : ℤˣ) : LineIsometry (S.functions ⊤) := constantIsometry _ (1, ε)
  choose f h hf using fun ε => exists_map_move_iff.2 (⟨map_zero _, rfl⟩ :
    (k ε).shift = 0 ∧ (k ε).translation = 0)
  have hb : Function.Bijective f := by
    refine ⟨fun ε ε' e => ?_, fun φ => ?_⟩
    · have e₁ : (k ε).sign = (k ε').sign := congrArg (fun g => g.sign)
        ((existsUnique_germ_eq_move (f ε)).unique ⟨h ε, hf ε⟩
          ⟨h ε', (congrArg LineObject.Map.germ e).trans (hf ε')⟩)
      exact Units.ext (Int.cast_injective ((map_intCast (S.evalAt x) _).symm.trans
        ((congrArg (S.evalAt x) e₁).trans (map_intCast (S.evalAt x) _))))
    · obtain ⟨g, ⟨h', hg⟩, -⟩ := existsUnique_germ_eq_move φ
      obtain ⟨h₁, h₂⟩ := exists_map_move_iff.1 ⟨φ, h', hg⟩
      obtain ⟨V, hV, hx, hs⟩ := exists_restrict_eq_or (M := S) g.oddIsometry.sign_mul_sign x.2
      have key (ε : ℤˣ) (e : S.restrict hV g.sign = ((ε : ℤ) : S.functions V)) : f ε = φ := by
        have e : g = k ε := LineIsometry.ext (h₁.trans (map_zero _).symm)
          (SuperCommAlgebra.OddIsometry.ext (eq_of_locally_eq fun s _ =>
            ⟨V, hV, Subsingleton.elim x.1 s ▸ hx, e.trans (map_intCast (S.restrict hV).toAlgHom
              _).symm⟩) h₂)
        subst e
        exact LineObject.Map.ext ((hf ε).trans hg.symm)
      exact hs.elim (fun e => ⟨1, key 1 (by simpa using e)⟩) fun e => ⟨-1, key _ (by simpa using e)⟩
  rw [← Nat.card_eq_of_bijective f hb, Nat.card_eq_fintype_card, Fintype.card_units_int]

end Supermanifold

end
