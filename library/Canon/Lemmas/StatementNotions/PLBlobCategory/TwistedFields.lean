import Canon.Lemmas.FurtherProofs.BlobGluing.AgreeingFields
import Canon.Lemmas.FurtherProofs.BlobGluing.CollarCovers
import Canon.Lemmas.FurtherProofs.BlobGluing.CutConditions
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedUnion
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Existence
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Intervals

/-!
# Twisting the collar of a cylinder

Let the cylinder `Y × [0, 1]` have a collar on its whole boundary.  A homeomorphism of the result
can stretch the part `Y × [a, b]` to the whole cylinder and push the rest of the cylinder into the
collar over the two ends.  Let `e'` consist of an image of `e` and of product fields on the rest of
the cylinder.  Then the homeomorphism takes `e'` with a product field on the collar to `e` with a
product field on the collar.

## Main results

* `PLBlob.SystemOfFields.map_eq_of_twist`
-/

open CategoryTheory Set PLTopology

noncomputable section

namespace PLBlob.SystemOfFields

open BoundaryPart OneBall

variable {n k l m : ℕ}

/-- A field that is a product field on the collar restricts to products of its restrictions to the
boundary. -/
theorem restricts_of_collarProj {S : SystemOfFields n} {V : Manifold (k + 1)} {J : OneBall}
    {b : S.Field V.boundary} {c : S.Field (V.boundary.cylinder J)}
    (hc : S.Restricts (V.boundary.cylinderProj J) b c)
    {w : S.Field ((whole V).collar J J.1.fst (.inl rfl))}
    (hw : S.Restricts ((whole V).collarCylinder J (.inl rfl)) w c) {T : Manifold l} {τ : T → V}
    {t : S.Field T} (hτ : S.RestrictsBd τ b t) {N : Manifold m}
    {f : N → (whole V).collar J J.1.fst (.inl rfl)} (hf : IsPL f) {g : N → T}
    (hfg : ∀ q, collarProj (f q) = τ (g q)) {z : S.Field N} (hz : S.Restricts g t z) :
    S.Restricts f w z := by
  obtain ⟨τ, rfl, ht⟩ := hτ
  let s (q : N) : V.boundary.cylinder J := Manifold.slice _ ((whole V).collarHeight (f q)) (τ (g q))
  have hs : (whole V).collarCylinder J (.inl rfl) ∘ s = f :=
    funext fun q => collar_ext rfl (hfg q).symm
  have hz := S.restricts_comp ht hz
  exact hs ▸ S.restricts_comp hw (S.restricts_of_comp (isPL_of_comp_injective
    ((whole V).isPL_collarCylinder _ _) ((whole V).collarCylinder_injective _ _) (hs ▸ hf)) hc hz)

/-- The part of a collar over a part `T` of the boundary. -/
theorem exists_collarPart {V : Manifold (k + 1)} (J : OneBall) {T : Manifold l} {τ : T → V}
    (hτ : IsPL τ) (hτ' : ∀ y, τ y ∈ range V.incl) :
    ∃ φ : T.cylinder J → (whole V).collar J J.1.fst (.inl rfl), IsPL φ ∧
      (∀ q, collarProj (φ q) = τ (T.cylinderProj J q)) ∧
        ∀ q y, V.incl (V.boundary.cylinderProj J q) = τ y →
          (whole V).collarCylinder J (.inl rfl) q ∈ range φ := by
  choose τ' hτ' using hτ'
  obtain rfl : V.incl ∘ τ' = τ := funext hτ'
  refine ⟨fun q => (whole V).collarCylinder J _ (Manifold.slice _ (T.cylinderHeight J q)
    (τ' (T.cylinderProj J q))), ((whole V).isPL_collarCylinder _ _).comp (isPL_cons
      (T.isPL_cylinderHeight J) ((isPL_of_comp_injective V.isPL_incl V.incl_injective hτ).comp
        (T.isPL_cylinderProj J)) fun _ => rfl), fun _ => rfl, fun q y h => ?_⟩
  exact ⟨T.slice (V.boundary.cylinderHeight J q) y, collar_ext rfl h.symm⟩

/-- Fields that agree on a set agree on every smaller one. -/
theorem AgreeOn.mono {S : SystemOfFields n} {W : Manifold k} {w w' : S.Field W} {A B : Set W}
    (h : S.AgreeOn l w w' B) (hA : A ⊆ B) : S.AgreeOn l w w' A :=
  let ⟨Z, f, z, hB, h⟩ := h
  ⟨Z, f, z, hA.trans hB, h⟩

variable {S : SystemOfFields (n + 1)} {Y : Manifold n} {a b : ℝ}

/-- **Twisting the collar** of a cylinder.  Let `κ` be a homeomorphism of the cylinder with a collar
that keeps the points of `Y`, maps `Y × [a, b]` to the whole cylinder by the inverse of `f`, and
maps the rest of the cylinder and the collar over the two ends to the collar over the two ends.  If
`e'` consists of the image of `e` under `f` and of product fields, then `κ` takes `e'` with a
product field on the collar to `e` with a product field on the collar. -/
theorem map_eq_of_twist (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (f : OneBall.unit ⟶ .mk hab)
    (κ : ((whole (Y.cylinder .unit)).collar .unit 0 (.inl rfl)).Homeo
      ((whole (Y.cylinder .unit)).collar .unit 0 (.inl rfl)))
    (hκ : ∀ w, Y.cylinderProj .unit (collarProj (κ w)) = Y.cylinderProj .unit (collarProj w))
    (hf : ∀ p, κ ((whole _).base .unit (.inl rfl) (Y.cylinderIncl (J := .mk hab) (J' := .unit)
      (Icc_subset_Icc ha hb) (Y.cylinderHomeo f p))) = (whole _).base .unit (.inl rfl) p)
    (hend : ∀ w y, collarProj w = Y.cylinderEnd .unit y → collarProj (κ w) = Y.cylinderEnd .unit y)
    (hstart : ∀ w y, collarProj w = Y.cylinderStart .unit y →
      collarProj (κ w) = Y.cylinderStart .unit y)
    (hb' : ∀ p, b ≤ (Y.cylinderHeight .unit p).1 → collarProj (κ ((whole _).base .unit (.inl rfl)
      p)) = Y.cylinderEnd .unit (Y.cylinderProj .unit p))
    (ha' : ∀ p, (Y.cylinderHeight .unit p).1 ≤ a → collarProj (κ ((whole _).base .unit (.inl rfl)
      p)) = Y.cylinderStart .unit (Y.cylinderProj .unit p))
    {d : S.Field Y.bdry} {x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}}
    {e e' : S.Field (Y.cylinder .unit)}
    (he : S.bd e ∈ S.boundaryConditions .unit (Y.cylinderStart _) (Y.cylinderEnd _)
      (Y.cylinderSide _) x.1 y.1 d)
    (hr : S.Restricts (Y.cylinderIncl (J := .mk hab) (J' := .unit) (Icc_subset_Icc ha hb) ∘
      Y.cylinderHomeo f) e' e)
    (hy : ∀ h : b < 1, ∃ z, S.Restricts (Y.cylinderProj (.mk h)) y.1 z ∧ S.Restricts (Y.cylinderIncl
      (J := .mk h) (J' := .unit) (Icc_subset_Icc_left (ha.trans hab.le))) e' z)
    (hx : ∀ h : 0 < a, ∃ z, S.Restricts (Y.cylinderProj (.mk h)) x.1 z ∧ S.Restricts (Y.cylinderIncl
      (J := .mk h) (J' := .unit) (Icc_subset_Icc_right (hab.le.trans hb))) e' z)
    {c} (hc : S.Restricts ((Y.cylinder .unit).boundary.cylinderProj .unit) (S.bd e) c) {w w'}
    (hw : S.Restricts ((whole _).base .unit (.inl rfl)) w e)
    (hwc : S.Restricts ((whole _).collarCylinder .unit (.inl rfl)) w c)
    (hw' : S.Restricts ((whole _).base .unit (.inl rfl)) w' e')
    (hwc' : S.Restricts ((whole _).collarCylinder .unit (.inl rfl)) w' c) : S.map κ w' = w := by
  obtain ⟨hx₀, hy₀, z, hz, hz₀⟩ := he
  obtain ⟨v, hv⟩ := S.exists_restricts_homeo κ w
  suffices v = w' from S.restricts_homeo_iff.1 (this ▸ hv)
  -- parts of the collar
  have piece {l : ℕ} {T : Manifold l} {τ : T → Y.cylinder .unit} {t : S.Field T}
      (hτ : S.RestrictsBd τ (S.bd e) t) {N : Manifold (n + 1)}
      {φ : N → (whole (Y.cylinder .unit)).collar .unit 0 (.inl rfl)} (hφ : IsPL φ) {g g' : N → T}
      (hg : ∀ q, collarProj (φ q) = τ (g q)) (hg' : ∀ q, collarProj (κ (φ q)) = τ (g' q))
      {u : S.Field N} (hu : S.Restricts g t u) (hu' : S.Restricts g' t u) :
      S.AgreeOn (n + 1) v w' (range φ) :=
    ⟨N, φ, u, subset_rfl, S.restricts_of_comp hφ hv (restricts_of_collarProj hc hwc hτ
      (κ.isPL.comp hφ) hg' hu'), restricts_of_collarProj hc hwc' hτ hφ hg hu⟩
  have h0 {N : Manifold (n + 1)} {ψ : N → Y.cylinder .unit} (hψ : IsPL ψ) {τ : Y → Y.cylinder .unit}
      {t : S.Field Y} (hτ : S.RestrictsBd τ (S.bd e) t) {g : N → Y}
      (hg : ∀ q, collarProj (κ ((whole _).base .unit (.inl rfl) (ψ q))) = τ (g q)) {u : S.Field N}
      (hu : S.Restricts g t u) (hu' : S.Restricts ψ e' u) :
      S.AgreeOn (n + 1) v w' (range ((whole _).base .unit (.inl rfl) ∘ ψ)) :=
    have hφ := ((whole (Y.cylinder .unit)).isPL_base .unit (.inl rfl)).comp hψ
    ⟨N, _, u, subset_rfl, S.restricts_of_comp hφ hv (restricts_of_collarProj hc hwc hτ
      (κ.isPL.comp hφ) hg hu), S.restricts_comp hw' hu'⟩
  have h1 : S.AgreeOn (n + 1) v w' (range ((whole _).base .unit (.inl rfl) ∘ Y.cylinderIncl
      (J := .mk hab) (J' := .unit) (Icc_subset_Icc ha hb) ∘ Y.cylinderHomeo f)) := by
    have hf' : κ ∘ (whole _).base .unit (.inl rfl) ∘ Y.cylinderIncl (J := .mk hab) (J' := .unit)
      (Icc_subset_Icc ha hb) ∘ Y.cylinderHomeo f = (whole _).base .unit (.inl rfl) := funext hf
    refine ⟨_, _, e, subset_rfl, S.restricts_of_comp (((whole _).isPL_base _ _).comp
      ((Y.isPL_cylinderIncl _).comp (Y.cylinderHomeo f).isPL)) hv ?_, S.restricts_comp hw' hr⟩
    rwa [hf']
  have h2 : S.AgreeOn (n + 1) v w' ((whole _).base .unit (.inl rfl) ''
      {p | b < (Y.cylinderHeight .unit p).1}) := by
    by_cases h : b < 1
    · obtain ⟨u, hu, hu'⟩ := hy h
      refine (h0 (Y.isPL_cylinderIncl _) hy₀ (fun q => hb' _ q.2.1.1) hu hu').mono ?_
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨⟨p.1, ⟨le_of_lt hp, p.2.1.2⟩, p.2.2⟩, rfl⟩
    · convert agreeOn_empty v w'
      refine image_eq_empty.2 (eq_empty_of_forall_notMem fun p hp => h (lt_of_lt_of_le hp ?_))
      exact p.2.1.2
  have h3 : S.AgreeOn (n + 1) v w' ((whole _).base .unit (.inl rfl) ''
      {p | (Y.cylinderHeight .unit p).1 < a}) := by
    by_cases h : 0 < a
    · obtain ⟨u, hu, hu'⟩ := hx h
      refine (h0 (Y.isPL_cylinderIncl (J := .mk h) _) hx₀ (fun q => ha' _ q.2.1.2) hu hu').mono ?_
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨⟨p.1, ⟨p.2.1.1, le_of_lt hp⟩, p.2.2⟩, rfl⟩
    · convert agreeOn_empty v w'
      refine image_eq_empty.2 (eq_empty_of_forall_notMem fun p hp => h (lt_of_le_of_lt ?_ hp))
      exact p.2.1.1
  have h4 {τ : Y → Y.cylinder .unit} (hτ : IsPL τ) {t : S.Field Y}
      (ht : S.RestrictsBd τ (S.bd e) t)
      (h : ∀ w y, collarProj w = τ y → collarProj (κ w) = τ y) : S.AgreeOn (n + 1) v w'
        ((whole _).collarCylinder .unit (.inl rfl) '' {q | ∃ y, Manifold.incl _
          (Manifold.cylinderProj _ .unit q) = τ y}) := by
    obtain ⟨φ, hφ, hφτ, hφr⟩ := exists_collarPart .unit hτ fun y =>
      let ⟨τ', h, _⟩ := ht; ⟨τ' y, congrFun h y⟩
    obtain ⟨u, hu⟩ := S.exists_restricts_product n.lt_succ_self
      (.inl (Y.isProduct_cylinderProj .unit)) t
    refine (piece ht hφ hφτ (fun q => h _ _ (hφτ q)) hu hu).mono ?_
    rintro _ ⟨q, ⟨y, hy⟩, rfl⟩
    exact hφr q y hy
  have h5 : S.AgreeOn (n + 1) v w' ((whole _).collarCylinder .unit (.inl rfl) '' {q | ∃ y,
      Manifold.incl _ (Manifold.cylinderProj _ .unit q) = Y.cylinderSide .unit y}) := by
    cases n with
    | zero =>
      convert agreeOn_empty v w'
      exact image_eq_empty.2 (eq_empty_of_forall_notMem fun q ⟨y, _⟩ => y.2.2.elim fun _ h => h.1)
    | succ n =>
      obtain ⟨φ, hφ, hφτ, hφr⟩ := exists_collarPart .unit (Y.isPL_cylinderSide .unit) fun y =>
        Y.mem_range_cylinder_incl.2 (.inr (.inr ⟨y, rfl⟩))
      obtain ⟨u, hu⟩ := S.exists_restricts_product (Nat.lt_succ_self _)
        (.inl ((Y.bdry.cylinder .unit).isProduct_cylinderProj .unit)) z
      let g (q : (Y.bdry.cylinder .unit).cylinder .unit) : Y.bdry.cylinder .unit :=
        Y.bdry.slice (Y.cylinderHeight .unit (collarProj (κ (φ q))))
          (Y.bdry.cylinderProj .unit (Manifold.cylinderProj _ .unit q))
      have hg q : collarProj (κ (φ q)) = Y.cylinderSide .unit (g q) :=
        Manifold.cylinder_ext rfl ((hκ _).trans (congrArg (Y.cylinderProj .unit) (hφτ q) :))
      have hg' : Y.cylinderSide .unit ∘ g = collarProj ∘ κ ∘ φ := funext fun q => (hg q).symm
      have hgPL : IsPL g := isPL_of_comp_injective (Y.isPL_cylinderSide .unit)
        (Y.cylinderSide_injective .unit) (hg' ▸ isPL_collarProj.comp (κ.isPL.comp hφ))
      have hu' := S.restricts_comp hz hu
      refine (piece hz₀ hφ hφτ hg hu (S.restricts_of_comp hgPL hz hu')).mono ?_
      rintro _ ⟨q, ⟨y, hy⟩, rfl⟩
      exact hφr q y hy
  refine (((((h1.union h2).union h3).union (h4 (Y.isPL_cylinderStart _) hx₀ hstart)).union
    (h4 (Y.isPL_cylinderEnd _) hy₀ hend)).union h5).eq fun u => ?_
  simp only [mem_union, or_assoc]
  obtain ⟨_, -, h⟩ := (whole (Y.cylinder .unit)).exists_isCover_base .unit
  obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := h.mem_or_mem u
  · rcases lt_or_ge b (Y.cylinderHeight .unit p).1 with hp | hp
    · exact .inr (.inl ⟨p, hp, rfl⟩)
    rcases lt_or_ge (Y.cylinderHeight .unit p).1 a with hp' | hp'
    · exact .inr (.inr (.inl ⟨p, hp', rfl⟩))
    obtain ⟨p', hp''⟩ := EquivLike.surjective (Y.cylinderHomeo f) ⟨p.1, ⟨hp', hp⟩, p.2.2⟩
    exact .inl ⟨p', congrArg (fun p => (whole _).base .unit (.inl rfl) (Y.cylinderIncl _ p)) hp''⟩
  · obtain ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩ := Y.mem_range_cylinder_incl.1 (mem_range_self
      (Manifold.cylinderProj _ .unit q))
    · exact .inr (.inr (.inr (.inl ⟨q, ⟨y, hy.symm⟩, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨q, ⟨y, hy.symm⟩, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨q, ⟨y, hy.symm⟩, rfl⟩))))

end PLBlob.SystemOfFields

end
