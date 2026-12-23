import Canon.Lemmas.Supergeometry.Line.Domain
import Canon.Lemmas.Supergeometry.Line.Rigidity

/-!
# Charts of families of super Euclidean lines in coordinates

## Main results

* `Supermanifold.LineChart.IsOpenEmbedding.exists_iso`: over a superdomain of dimension `p|q` the
  charts of a family are isomorphic to superdomains of dimension `p+1|q+1`.
* `Supermanifold.LineChart.IsometricAt.eq_one`: an isometry that multiplies the time and the odd
  coordinate by real numbers keeps the time and keeps the odd coordinate up to sign.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

theorem Hom.pullTo_const {M N : Supermanifold.{u}} {x : N.space} {V : Opens N.space} (h : x ∈ V)
    {W : Opens M.space} (hW : W ≤ Opens.comap (const M x).toContinuousMap V) (a : N.functions V) :
    (const M x).pullTo hW a = algebraMap ℝ _ (N.evalAt ⟨x, h⟩ a) :=
  (congrArg (M.restrict hW) (pullback_const M h a)).trans ((M.restrict hW).toAlgHom.commutes _)

/-- The odd coordinate of `ℝ^{0|1}` is not zero. -/
theorem oddCoordinate_ne_zero : (oddCoordinate 0 : (superDomain 0 1 ⊤).functions ⊤) ≠ 0 := by
  intro h
  have h' : (Pi.single 0 1 : Fin 1 → ℝ) = 0 := ExteriorAlgebra.ι_leftInverse.injective
    ((congrFun (congrArg Subtype.val h) ⟨0, ⟨0, trivial⟩, trivial, rfl⟩).trans (map_zero _).symm)
  simpa using congrFun h' 0

namespace LineChart

open SuperCommAlgebra (LinePoint LineIsometry)

section Domain

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))} {M : Supermanifold.{0}}
  {π : Hom M (superDomain p q W)} {c : LineChart M}

/-- Over a superdomain of dimension `p|q` a chart is isomorphic to a superdomain of dimension
`p+1|q+1`. -/
theorem IsOpenEmbedding.exists_iso (hc : c.IsOpenEmbedding π) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin (p + 1))))
      (f : Hom (superDomain (p + 1) (q + 1) V) (M.sub c.domain))
      (g : Hom (M.sub c.domain) (superDomain (p + 1) (q + 1) V)),
        f.comp g = .id _ ∧ g.comp f = .id _ := by
  let V : Opens (EuclideanSpace ℝ (Fin (p + 1))) :=
    ⟨initialLast p ⁻¹' (Prod.map Subtype.val id '' range (c.position π)),
      ((W.2.isOpenEmbedding_subtypeVal.prodMap .id).isOpenMap _ hc.1.isOpen_range).preimage
        (initialLast p).continuous⟩
  have h : ∀ x ∈ V, initial x ∈ W := by
    rintro x ⟨z, -, hz⟩
    exact (congrArg (fun z => z.1 ∈ W) hz).mp z.1.2
  have hd := isOpenEmbedding_domainChart (q := q) h
  obtain ⟨k, ⟨hk, hkp, hkm⟩, -⟩ := hc.2 _ (domainProj q h) (domainChart q V).coords fun x => by
    obtain ⟨z, hz, e⟩ := x.1.2
    refine (congrArg (· ∈ range (c.position π)) ?_).mp hz
    refine Prod.ext (Subtype.ext ((congrArg Prod.fst e).trans (domainProj_apply h x.1).symm)) ?_
    exact (congrArg Prod.snd e).trans (evalAt_evenCoordinate x _).symm
  have hi : (⊤ : Opens (M.sub c.domain).space) ≤
    Opens.comap (M.incl c.domain).toContinuousMap c.domain := fun x _ => x.2
  obtain ⟨g, ⟨-, hgp, hgm⟩, -⟩ := hd.2 (M.sub c.domain) (π.comp (M.incl c.domain))
    (c.coords.map ((M.incl c.domain).pullTo hi)) fun x => by
      have hx : (initialLast p).symm (Prod.map Subtype.val id (c.position π x.1)) ∈ V :=
        (congrArg (· ∈ Prod.map Subtype.val id '' range (c.position π))
          ((initialLast p).apply_symm_apply _)).mpr ⟨_, ⟨x.1, rfl⟩, rfl⟩
      refine ⟨⟨⟨_, hx⟩, trivial⟩, (position_domainChart h _).trans ?_⟩
      have e := (initialLast p).apply_symm_apply (Prod.map Subtype.val id (c.position π x.1))
      refine Prod.ext (Subtype.ext ((domainProj_apply h _).trans (congrArg Prod.fst e))) ?_
      exact (congrArg Prod.snd e).trans (Hom.evalAt_pullTo (M.incl c.domain) hi _ x).symm
  have hkm' := map_pullTo hk hkm
  have hgm' := map_pullTo (c := domainChart q V) (fun _ => trivial) hgm
  refine ⟨V, k.lift hk, g, incl_comp_injective ?_, ?_⟩
  · rw [← Hom.comp_assoc, incl_comp_lift]
    refine hc.hom_ext (fun t => hk _) (fun t => t.2) ?_ ?_
    · exact (congrArg (Hom.comp · g) hkp).trans hgp
    · refine (congrArg (LinePoint.map · c.coords) (k.pullTo_comp_pullTo g (W := ⊤)
        (fun t _ => hk t) fun _ _ => trivial)).symm.trans ?_
      exact (congrArg (LinePoint.map _) hkm').trans hgm'
  · refine hd.hom_ext (fun _ => trivial) (fun _ => trivial) ?_ ?_
    · refine (congrArg (Hom.comp · (k.lift hk)) hgp).trans ?_
      exact (congrArg π.comp (incl_comp_lift k hk)).trans hkp
    · refine (congrArg (LinePoint.map · (domainChart q V).coords) (g.pullTo_comp_pullTo (k.lift hk)
        (V := ⊤) (W := ⊤) (fun _ _ => trivial) fun _ _ => trivial)).symm.trans ?_
      refine (congrArg (LinePoint.map ((k.lift hk).pullTo (V := ⊤) (W := ⊤) fun _ _ => trivial))
        hgm').trans ?_
      refine (congrArg (LinePoint.map · c.coords) ((M.incl c.domain).pullTo_comp_pullTo (k.lift hk)
        (W := ⊤) hi fun _ _ => trivial)).trans ?_
      refine (congrArg (LinePoint.map · c.coords) (Hom.pullTo_congr (incl_comp_lift k hk) _
        fun t _ => hk t)).trans (hkm'.trans ?_)
      exact (LinePoint.ext (Supermanifold.restrict_refl _ _ _)
        (Supermanifold.restrict_refl _ _ _)).symm

end Domain

/-- Isometric charts measure the same differences of time between nearby points with the same
parameters. -/
theorem IsometricAt.time_sub_time {M S : Supermanifold.{u}} {p : Hom M S} {c c' : LineChart M}
    {y : M.space} (h : c.IsometricAt p c' y) : ∃ (W : Opens M.space) (h : W ≤ c.domain)
      (h' : W ≤ c'.domain), y ∈ W ∧ ∀ z z' : W, p z.1 = p z'.1 →
        M.evalAt ⟨z.1, h' z.2⟩ c'.coords.time - M.evalAt ⟨z'.1, h' z'.2⟩ c'.coords.time =
          M.evalAt ⟨z.1, h z.2⟩ c.coords.time - M.evalAt ⟨z'.1, h z'.2⟩ c.coords.time := by
  obtain ⟨V, g, W, h, h', hV, hyW, e⟩ := h
  have key (z : W) : M.evalAt ⟨z.1, h' z.2⟩ c'.coords.time =
      S.evalAt ⟨p z.1, hV z.2⟩ g.shift + M.evalAt ⟨z.1, h z.2⟩ c.coords.time := by
    refine (evalAt_restrict h' z _).symm.trans ((congrArg (fun c => M.evalAt z c.time) e).trans
      ((evalAt_time_apply _ _ z).trans (congrArg₂ (· + ·) ?_ ?_)))
    exacts [Hom.evalAt_pullTo p hV g.shift z, evalAt_restrict h z _]
  refine ⟨W, h, h', hyW, fun z z' hz => ?_⟩
  rw [key, key]
  simp only [hz, add_sub_add_left_eq_sub]

section Scale

variable {M S : Supermanifold.{0}} {p : Hom M S} {c c' : LineChart M} {y : M.space}

/-- Near each point of a chart there are points with the same parameters and another time. -/
theorem IsOpenEmbedding.exists_time_ne (hc : c.IsOpenEmbedding p) {U : Opens M.space}
    (hU : U ≤ c.domain) (hy : y ∈ U) : ∃ z : U, p z.1 = p y ∧
      M.evalAt ⟨z.1, hU z.2⟩ c.coords.time ≠ M.evalAt ⟨y, hU hy⟩ c.coords.time := by
  let t := M.evalAt ⟨y, hU hy⟩ c.coords.time
  have hO : IsOpen ((fun r : ℝ => (p y, r)) ⁻¹' (c.position p '' (Subtype.val ⁻¹' U))) :=
    (hc.1.isOpenMap _ (U.2.preimage continuous_subtype_val)).preimage (by fun_prop)
  obtain ⟨r, ⟨z, hz, e⟩, hr⟩ := (dense_compl_singleton t).inter_open_nonempty _ hO
    ⟨t, ⟨y, hU hy⟩, hy, rfl⟩
  exact ⟨⟨z.1, hz⟩, congrArg Prod.fst e, fun h => hr ((congrArg Prod.snd e).symm.trans h)⟩

/-- Through each point of a chart there is an odd line. -/
theorem IsOpenEmbedding.exists_oddLine (hc : c.IsOpenEmbedding p) (hy : y ∈ c.domain) :
    ∃ (g : Hom (superDomain 0 1 ⊤) M) (hg : ∀ t, g t ∈ c.domain), (∀ t, g t = y) ∧
      p.comp g = .const _ (p y) ∧
        g.pullTo (W := ⊤) (fun t _ => hg t) c.coords.odd = oddCoordinate 0 := by
  let T := superDomain 0 1 ⊤
  let r := M.evalAt ⟨y, hy⟩ c.coords.time
  have hr (t : (⊤ : Opens T.space)) : T.evalAt t (algebraMap ℝ _ r) = r := (T.evalAt t).commutes r
  obtain ⟨g, ⟨hg, hgp, hgm⟩, -⟩ := hc.2 T (.const T (p y)) ⟨algebraMap ℝ _ r, oddCoordinate 0,
    (T.functions ⊤).parity.commutes _, parity_oddCoordinate 0⟩ fun t =>
      ⟨⟨y, hy⟩, Prod.ext rfl (hr t).symm⟩
  refine ⟨g, hg, fun t => ?_, hgp, congrArg LinePoint.odd (map_pullTo hg hgm)⟩
  have e : c.position p ⟨g t, hg t⟩ = c.position p ⟨y, hy⟩ :=
    (position_of_coords_eq hg hgp hgm t).trans (Prod.ext rfl (hr ⟨t, trivial⟩))
  exact congrArg Subtype.val (hc.1.injective e)

/-- Isometries between charts compose. -/
theorem SendsAt.mul {c'' : LineChart M} {V V' : Opens S.space} {g : LineIsometry (S.functions V)}
    {g' : LineIsometry (S.functions V')} (h : c.SendsAt p c' g y) (h' : c'.SendsAt p c'' g' y) :
    c.SendsAt p c'' (g'.map (S.restrict (inf_le_right : V ⊓ V' ≤ V')) *
      g.map (S.restrict inf_le_left)) y := by
  obtain ⟨X, h₁, h₂, hV, hy, e⟩ := h
  obtain ⟨W, hWX, h₃, h₄, hV', hy', e'⟩ := h'.restrict hy
  have hW : W ≤ Opens.comap p.toContinuousMap (V ⊓ V') := fun x hx => ⟨hV (hWX hx), hV' hx⟩
  refine ⟨W, hWX.trans h₁, h₄, hW, hy', e'.trans ?_⟩
  have e₁ := congrArg (LinePoint.map (M.restrict hWX)) e
  rw [LineIsometry.map_apply, map_restrict_restrict, map_restrict_restrict, LineIsometry.map_map,
    p.restrict_comp_pullTo] at e₁
  rw [e₁, LineIsometry.map_mul, LineIsometry.apply_mul, LineIsometry.map_map, LineIsometry.map_map,
    p.pullTo_comp_restrict, p.pullTo_comp_restrict]

/-- An isometry that multiplies the time and the odd coordinate by real numbers keeps the time, and
it keeps the odd coordinate up to sign. -/
theorem IsometricAt.eq_one (hc : c.IsOpenEmbedding p) (h : c.IsometricAt p c' y)
    {U : Opens M.space} {hU : U ≤ c.domain} {hU' : U ≤ c'.domain} (hy : y ∈ U) {r s : ℝ}
    (ht : M.restrict hU' c'.coords.time = r • M.restrict hU c.coords.time)
    (ho : M.restrict hU' c'.coords.odd = s • M.restrict hU c.coords.odd) :
    r = 1 ∧ (s = 1 ∨ s = -1) := by
  constructor
  · obtain ⟨W, hW, hW', hyW, key⟩ := h.time_sub_time
    have hWU : W ⊓ U ≤ c.domain := inf_le_left.trans hW
    obtain ⟨z, hz, hne⟩ := hc.exists_time_ne hWU ⟨hyW, hy⟩
    have h₁ (x : U) : M.evalAt ⟨x.1, hU' x.2⟩ c'.coords.time =
        r * M.evalAt ⟨x.1, hU x.2⟩ c.coords.time := by
      rw [← evalAt_restrict hU' x, ht, map_smul, evalAt_restrict, smul_eq_mul]
    have h₂ := key ⟨z.1, z.2.1⟩ ⟨y, hyW⟩ hz
    rw [h₁ ⟨z.1, z.2.2⟩, h₁ ⟨y, hy⟩, ← mul_sub] at h₂
    exact mul_right_cancel₀ (sub_ne_zero.2 hne) (h₂.trans (one_mul _).symm)
  · obtain ⟨V, k, W, hW, hW', hV, hyW, e⟩ := h
    obtain ⟨g, hg, hgy, hgp, hgo⟩ := hc.exists_oddLine (hU hy)
    have hX (t) : g t ∈ W ⊓ U := (hgy t).symm ▸ ⟨hyW, hy⟩
    let γ {X : Opens M.space} (h : W ⊓ U ≤ X) : SuperCommAlgebra.Hom (M.functions X) _ :=
      g.pullTo (W := ⊤) fun t _ => h (hX t)
    have hγ {X X' : Opens M.space} (h : W ⊓ U ≤ X) (h' : X ≤ X') (a : M.functions X') :
        γ h (M.restrict h' a) = γ (h.trans h') a :=
      congrArg (fun k : SuperCommAlgebra.Hom _ _ => k a)
        (g.pullTo_comp_restrict (W := ⊤) (fun t _ => h (hX t)) h')
    have hγp (a : S.functions V) : γ inf_le_left (p.pullTo hV a) =
        algebraMap ℝ _ (S.evalAt ⟨p y, hV hyW⟩ a) := by
      refine (congrArg (fun k : SuperCommAlgebra.Hom _ _ => k a) ((p.pullTo_comp_pullTo g (W' := ⊤)
        hV fun t _ => (hX t).1).trans (Hom.pullTo_congr hgp _ fun _ _ => hV hyW))).trans ?_
      exact Hom.pullTo_const (x := p y) (V := V) (hV hyW) _ a
    have h₁ : γ inf_le_left (M.restrict hW' c'.coords.odd) = γ inf_le_left
        (p.pullTo hV k.translation + p.pullTo hV k.sign * M.restrict hW c.coords.odd) :=
      congrArg (γ inf_le_left) (congrArg LinePoint.odd e)
    rw [hγ, ← hγ inf_le_right hU', ho, map_smul, hγ, map_add, map_mul, hγp, hγp, hγ,
      evalAt_of_odd k.oddIsometry.parity_translation, map_zero, zero_add, ← Algebra.smul_def] at h₁
    have hs : s = S.evalAt ⟨p y, hV hyW⟩ k.sign :=
      smul_left_injective ℝ oddCoordinate_ne_zero (hgo ▸ h₁)
    refine hs ▸ mul_self_eq_one_iff.1 ?_
    rw [← map_mul, k.oddIsometry.sign_mul_sign, map_one]

end Scale

end LineChart

end Supermanifold

end
